/-
Growth and density of sum-free sequences
OpenAI Codex (2026). Lean 4.31.0, Mathlib v4.31.0.
The first part is adapted from MIT-licensed work by Will Blair.
The original attribution and license are included below.

The new results are in namespace AGrowth.
See Standard and standard_iff for the mathematical definition.
For the main statements search for problem_I, sharp_problem_I, slope_series,
root_series, lower_law, problem_I_regular, criterion_both,
iterated_log_threshold, density_criterion, thin_points, density_threshold,
conjugate_law, optimal_exponent, arbitrary_factor, sharp_factor,
slow_law, slow_example, failure_of_series, slow_optimum,
iterated_oscillation, iterated_optimum and Reset.quartic_counterexample.
The sequence indexed by i : ℕ has mathematical index i+1.
-/
import Mathlib

/-
Portions adapted for this single-module build from Will Blair, lean-proofs,
starfleet/erdos-254/Research, commit 4f915a323443bfb1709a6805a013812016dca88a.
https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-254

MIT License

Copyright (c) 2026 Will Blair

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

NOTICE — third-party files (from the upstream repository, unrelated to this excerpt)

ErdosProblems/Erdos154.lean is a third-party formalization included as a build
dependency for the 154 sumset proof. It is the Lean formalization of Lindström's
residue-distribution theorem for Sidon sets (formal authors Aristotle and Wouter
van Doorn), hosted via plby/lean-proofs, and is used under its original license
as stated in its file header. Mathlib is licensed under Apache-2.0.

-/

/-! ## PiecewiseAssembly.lean -/

namespace Erdos254.PiecewiseAssembly

open scoped BigOperators

noncomputable section

/-- `n` is a sum of distinct members of `B` (the empty sum is allowed). -/
def Representable (B : Set ℕ) (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ b ∈ s, b ∈ B) ∧ ∑ b ∈ s, b = n

lemma representable_mono {B C : Set ℕ} (hBC : B ⊆ C) {n : ℕ}
    (hn : Representable B n) : Representable C n := by
  obtain ⟨s, hsB, rfl⟩ := hn
  exact ⟨s, fun b hb => hBC (hsB b hb), rfl⟩

lemma representable_add_of_disjoint {B C : Set ℕ} (hBC : Disjoint B C)
    {m n : ℕ} (hm : Representable B m) (hn : Representable C n) :
    Representable (B ∪ C) (m + n) := by
  classical
  obtain ⟨s, hsB, rfl⟩ := hm
  obtain ⟨t, htC, rfl⟩ := hn
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    exact Set.disjoint_left.mp hBC (hsB x hxs) (htC x hxt)
  refine ⟨s ∪ t, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxs | hxt
    · exact Or.inl (hsB x hxs)
    · exact Or.inr (htC x hxt)
  · rw [Finset.sum_union hst]

/-- A one-sided set is thick if it contains intervals of every finite length. -/
def IsThick (T : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ k : ℕ, k ≤ L → a + k ∈ T

/-- A finite family of disjoint correction sums which covers every translate
of `good` converts a piecewise-good representability statement into thickness. -/
theorem correction_cover_makes_union_thick
    (B C : Set ℕ) (hBC : Disjoint B C)
    (J : Set ℕ) (good : ℕ → Prop)
    (hJ : IsThick J)
    (hpiece : ∀ n : ℕ, n ∈ J → good n → Representable B n)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Representable C q)
    (N₀ : ℕ)
    (hcover : ∀ n : ℕ, N₀ ≤ n →
      ∃ q ∈ Q, q ≤ n ∧ good (n - q)) :
    IsThick {n | Representable (B ∪ C) n} := by
  intro L
  let M := ∑ q ∈ Q, q
  obtain ⟨a, ha⟩ := hJ (N₀ + M + L)
  refine ⟨a + N₀ + M, ?_⟩
  intro k hk
  let n := a + N₀ + M + k
  have hn0 : N₀ ≤ n := by omega
  obtain ⟨q, hqQ, hqn, hgood⟩ := hcover n hn0
  have hqM : q ≤ M := by
    calc
      q = ∑ x ∈ ({q} : Finset ℕ), x := by simp
      _ ≤ ∑ x ∈ Q, x := Finset.sum_le_sum_of_subset (by simpa using hqQ)
  have hJmem : n - q ∈ J := by
    have heq : n - q = a + (N₀ + M + k - q) := by omega
    rw [heq]
    apply ha
    omega
  have hrepB := hpiece (n - q) hJmem hgood
  have hrep := representable_add_of_disjoint hBC hrepB (hQ q hqQ)
  have hnq : n - q + q = n := by omega
  rw [hnq] at hrep
  simpa [n, Nat.add_assoc] using hrep

/-- Adding a syndetic distinct-subset-sum set to a thick representability set
makes all sufficiently large integers representable, with disjointness ensuring
that no summand is reused. -/
theorem thick_add_syndetic_is_cofinite
    (E D : Set ℕ) (hED : Disjoint E D)
    (hthick : IsThick {n | Representable E n})
    (K : ℕ)
    (hsyndetic : ∀ n : ℕ, ∃ s : ℕ,
      Representable D s ∧ s ≤ n ∧ n ≤ s + K) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Representable (E ∪ D) n := by
  obtain ⟨a, ha⟩ := hthick K
  refine ⟨a + K, ?_⟩
  intro n hn
  obtain ⟨s, hsD, hslo, hshi⟩ := hsyndetic (n - a)
  let k := n - a - s
  have hk : k ≤ K := by omega
  have htE : Representable E (a + k) := ha k hk
  have heq : a + k + s = n := by omega
  have hadd := representable_add_of_disjoint hED htE hsD
  rwa [heq] at hadd

/-- Fully assembled abstract criterion: piecewise-good sums from `B`, a finite
correction cover from disjoint `C`, and a disjoint syndetic class `D` imply
cofinite distinct subset-sum representability. -/
theorem piecewise_correction_syndetic_assembly
    (B C D : Set ℕ)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (J : Set ℕ) (good : ℕ → Prop)
    (hJ : IsThick J)
    (hpiece : ∀ n : ℕ, n ∈ J → good n → Representable B n)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, Representable C q)
    (N₁ : ℕ) (hcover : ∀ n : ℕ, N₁ ≤ n →
      ∃ q ∈ Q, q ≤ n ∧ good (n - q))
    (K : ℕ) (hsyndetic : ∀ n : ℕ, ∃ s : ℕ,
      Representable D s ∧ s ≤ n ∧ n ≤ s + K) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Representable (B ∪ C ∪ D) n := by
  have hthick := correction_cover_makes_union_thick B C hBC J good hJ hpiece
    Q hQ N₁ hcover
  have hUnionD : Disjoint (B ∪ C) D := hBD.union_left hCD
  simpa [Set.union_assoc] using
    thick_add_syndetic_is_cofinite (B ∪ C) D hUnionD hthick K hsyndetic

end

end Erdos254.PiecewiseAssembly


/-! ## GeneralBFWReduction.lean -/

namespace Erdos254.GeneralBFWReduction

open scoped Topology BigOperators
open Erdos254.PiecewiseAssembly

noncomputable section

/-- Standard set-theoretic BFW theorem in exactly the finite-torus form needed
here. -/
def SyndeticSumsetPiecewiseBohr : Prop :=
  ∀ S₀ S₁ : Set ℕ,
    (∀ i : Fin 2, ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ (if i = 0 then S₀ else S₁) ∧ s ≤ n ∧ n ≤ s + K) →
    ∃ d : ℕ, ∃ α : Fin d → ℝ,
      ∃ U : Set (UnitAddTorus (Fin d)), IsOpen U ∧
      ∃ n₀ : ℕ, n₀ • (fun i => (α i : UnitAddCircle)) ∈ U ∧
      ∃ J : Set ℕ, IsThick J ∧
      ∀ n : ℕ, n ∈ J → n • (fun i => (α i : UnitAddCircle)) ∈ U →
        ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = n

end
end Erdos254.GeneralBFWReduction


/-! ## FiniteEmbeddingPiecewiseBohrOrbit.lean -/

namespace Erdos254.FiniteEmbeddingPiecewiseBohrOrbit

open Filter Topology
open Erdos254.PiecewiseAssembly

noncomputable section

/-- Orbit-point strengthening of F-073: if the original open set contains a
forward orbit point, so does the reassembled open set. -/
theorem piecewise_bohr_of_finite_embedding_orbit
    {T : Type*} [TopologicalSpace T] [T2Space T] [AddCommGroup T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (a : T) (U : Set T) (hUopen : IsOpen U)
    (u₀ : ℕ) (hu₀ : u₀ • a ∈ U)
    (S : Set ℕ)
    (hembed : ∀ F : Finset ℕ,
      (∀ n ∈ F, n • a ∈ U) →
      ∃ r : ℕ, ∀ n ∈ F, n + r ∈ S) :
    ∃ W : Set T, IsOpen W ∧
      ∃ n₀ : ℕ, n₀ • a ∈ W ∧
      ∃ J : Set ℕ, IsThick J ∧
        ∀ n : ℕ, n ∈ J → n • a ∈ W → n ∈ S := by
  classical
  let F : ℕ → Finset ℕ := fun L =>
    (Finset.range (L + 1)).filter (fun n => n • a ∈ U)
  have hF : ∀ L n, n ∈ F L ↔ n ≤ L ∧ n • a ∈ U := by
    intro L n
    simp [F]
  have hr_exists : ∀ L, ∃ r : ℕ, ∀ n : ℕ,
      n ≤ L → n • a ∈ U → n + r ∈ S := by
    intro L
    obtain ⟨r, hr⟩ := hembed (F L) (fun n hn => (hF L n).mp hn |>.2)
    exact ⟨r, fun n hnL hnU => hr n ((hF L n).mpr ⟨hnL, hnU⟩)⟩
  choose r hr using hr_exists
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  let y : T := Ultrafilter.extend (fun L => r L • a) p
  have hlim : Tendsto (fun L => r L • a) (↑p : Filter ℕ) (𝓝 y) :=
    ultrafilter_extend_eq_iff.mp rfl
  have hsubEventually :
      ∀ᶠ z : T × T in (𝓝 (u₀ • a + y, y)), z.1 - z.2 ∈ U := by
    apply continuous_sub.continuousAt
    simpa using hUopen.mem_nhds hu₀
  rw [nhds_prod_eq] at hsubEventually
  obtain ⟨pW, hpW, pV, hpV, hpWV⟩ :=
    eventually_prod_iff.mp hsubEventually
  obtain ⟨W, hWsub, hWopen, huW⟩ := eventually_nhds_iff.mp hpW
  have hphaseV : ∀ᶠ L in (↑p : Filter ℕ), pV (r L • a) := hlim hpV
  let I : Set ℕ := {L | pV (r L • a)}
  have hIunbounded : ∀ K : ℕ, ∃ L ∈ I, K ≤ L := by
    intro K
    have hge : ∀ᶠ L : ℕ in (↑p : Filter ℕ), K ≤ L :=
      Ultrafilter.of_le atTop (eventually_ge_atTop K)
    obtain ⟨L, hLI, hLK⟩ := (hphaseV.and hge).exists
    exact ⟨L, hLI, hLK⟩
  let J : Set ℕ := {n | ∃ L ∈ I, ∃ k : ℕ, k ≤ L ∧ n = r L + k}
  have hJthick : IsThick J := by
    intro K
    obtain ⟨L, hLI, hKL⟩ := hIunbounded K
    exact ⟨r L, fun k hk => ⟨L, hLI, k, hk.trans hKL, rfl⟩⟩
  have hlimAdd : Tendsto (fun L => u₀ • a + r L • a)
      (↑p : Filter ℕ) (𝓝 (u₀ • a + y)) := tendsto_const_nhds.add hlim
  have hphaseW : ∀ᶠ L in (↑p : Filter ℕ), u₀ • a + r L • a ∈ W :=
    hlimAdd (hWopen.mem_nhds huW)
  obtain ⟨L₀, hL₀⟩ := hphaseW.exists
  refine ⟨W, hWopen, u₀ + r L₀, ?_, J, hJthick, ?_⟩
  · simpa [add_nsmul] using hL₀
  · intro n hnJ hnW
    obtain ⟨L, hLI, k, hkL, rfl⟩ := hnJ
    have hkphase : k • a ∈ U := by
      change pV (r L • a) at hLI
      have hp := hpWV (hWsub _ hnW) hLI
      simpa [add_nsmul] using hp
    simpa [Nat.add_comm] using hr L k hkL hkphase

end

end Erdos254.FiniteEmbeddingPiecewiseBohrOrbit


/-! ## SyndeticDensityBlocks.lean -/

namespace Erdos254.SyndeticDensityBlocks

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A backward-gap bound supplies at least one point in each disjoint block of
length `K+1`. -/
theorem card_filter_range_mul_lower
    (S : Set ℕ) (K m : ℕ)
    (hS : ∀ n : ℕ, ∃ s : ℕ, s ∈ S ∧ s ≤ n ∧ n ≤ s + K) :
    m ≤ ((Finset.range (m * (K + 1))).filter (fun n => n ∈ S)).card := by
  let Q := K + 1
  have hex : ∀ i : Fin m, ∃ s : ℕ,
      s ∈ S ∧ i.val * Q ≤ s ∧ s < (i.val + 1) * Q := by
    intro i
    obtain ⟨s, hsS, hslow, hshigh⟩ := hS ((i.val + 1) * Q - 1)
    refine ⟨s, hsS, ?_, ?_⟩
    · dsimp [Q] at hslow hshigh ⊢
      have hpos : 0 < (i.val + 1) * (K + 1) := by positivity
      have heq : (i.val + 1) * (K + 1) =
          i.val * (K + 1) + (K + 1) := by ring
      omega
    · dsimp [Q] at hslow hshigh ⊢
      have hpos : 0 < (i.val + 1) * (K + 1) := by positivity
      omega
  choose s hsS hslo hshi using hex
  have hinj : Function.Injective s := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hijlt | hjilt
    · have hblocks : (i.val + 1) * Q ≤ j.val * Q :=
        Nat.mul_le_mul_right Q (by omega)
      have hslt : s i < s j := (hshi i).trans_le (hblocks.trans (hslo j))
      exact (ne_of_lt hslt) hij
    · have hblocks : (j.val + 1) * Q ≤ i.val * Q :=
        Nat.mul_le_mul_right Q (by omega)
      have hslt : s j < s i := (hshi j).trans_le (hblocks.trans (hslo i))
      exact (ne_of_gt hslt) hij
  have hmem : ∀ i, s i ∈
      (Finset.range (m * (K + 1))).filter (fun n => n ∈ S) := by
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, hsS i⟩
    have hi : i.val + 1 ≤ m := i.isLt
    have htop : (i.val + 1) * Q ≤ m * Q := Nat.mul_le_mul_right Q hi
    simpa [Q] using (hshi i).trans_le htop
  let emb : Fin m ↪ {n // n ∈
      (Finset.range (m * (K + 1))).filter (fun n => n ∈ S)} :=
    ⟨fun i => ⟨s i, hmem i⟩, fun i j h => hinj (congrArg Subtype.val h)⟩
  simpa using Fintype.card_le_of_injective emb emb.injective

end

end Erdos254.SyndeticDensityBlocks


/-! ## CrossAlignment.lean -/

namespace Erdos254.CrossAlignment

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Two finite subsets of `[0,L)` have a common exact-sum fiber of size at
least their product divided by `2L`. -/
theorem exists_large_exact_sum_fiber
    (A B : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (hA : ∀ x ∈ A, x < L) (hB : ∀ y ∈ B, y < L) :
    ∃ r : ℕ, r < 2 * L ∧ ∃ C : Finset ℕ,
      A.card * B.card ≤ (2 * L) * C.card ∧
      (∀ x ∈ C, x ∈ A ∧ ∃ y ∈ B, x + y = r) := by
  let pairs := A.product B
  let D : ℕ → Finset (ℕ × ℕ) := fun r =>
    pairs.filter (fun p => p.1 + p.2 = r)
  have hsum : ∑ r ∈ Finset.range (2 * L), (D r).card = pairs.card := by
    dsimp [D]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      (∑ x ∈ pairs, ∑ r ∈ Finset.range (2 * L),
          if x.1 + x.2 = r then 1 else 0) = ∑ _x ∈ pairs, 1 := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hplt : p.1 + p.2 < 2 * L := by
          have hx := hA p.1 hp'.1
          have hy := hB p.2 hp'.2
          omega
        simp [hplt]
      _ = pairs.card := by simp
  have hrange : (Finset.range (2 * L)).Nonempty := by
    simp [hL.ne']
  obtain ⟨r, hrRange, hrmax⟩ :=
    Finset.exists_max_image (Finset.range (2 * L)) (fun r => (D r).card) hrange
  have hlargeD : A.card * B.card ≤ (2 * L) * (D r).card := by
    have havg := Finset.sum_le_card_nsmul (Finset.range (2 * L))
      (fun q => (D q).card) ((D r).card) hrmax
    rw [hsum] at havg
    dsimp [pairs] at havg
    simp only [Finset.card_product, Finset.card_range] at havg
    exact havg
  have hfstinj : Set.InjOn Prod.fst (D r : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    have hpD := Finset.mem_filter.mp hp
    have hqD := Finset.mem_filter.mp hq
    apply Prod.ext
    · exact hpq
    · have hpsum := hpD.2
      have hqsum := hqD.2
      omega
  let C : Finset ℕ := (D r).image Prod.fst
  have hcardC : C.card = (D r).card := Finset.card_image_iff.mpr hfstinj
  refine ⟨r, Finset.mem_range.mp hrRange, C, ?_, ?_⟩
  · rwa [hcardC]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hpD, rfl⟩ := hx
    have hp := Finset.mem_filter.mp hpD
    have hpPair := Finset.mem_product.mp hp.1
    exact ⟨hpPair.1, p.2, hpPair.2, hp.2⟩

end

end Erdos254.CrossAlignment


/-! ## DenseChunk.lean -/

namespace Erdos254.DenseChunk

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Partition a finite subset of `[0,mR)` into `R` consecutive chunks and
choose one whose translated copy has at least the average cardinality. -/
theorem exists_dense_chunk
    (C : Finset ℕ) (m R : ℕ) (hm : 0 < m) (hR : 0 < R)
    (hC : ∀ x ∈ C, x < m * R) :
    ∃ c : ℕ, c < R ∧ ∃ B : Finset ℕ,
      C.card ≤ R * B.card ∧
      ∀ x ∈ B, x < m ∧ c * m + x ∈ C := by
  let D : ℕ → Finset ℕ := fun c =>
    C.filter (fun x => c * m ≤ x ∧ x < (c + 1) * m)
  have hsum : ∑ c ∈ Finset.range R, (D c).card = C.card := by
    dsimp [D]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      (∑ x ∈ C, ∑ c ∈ Finset.range R,
          if c * m ≤ x ∧ x < (c + 1) * m then 1 else 0) =
          ∑ _x ∈ C, 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxlt := hC x hx
        let c := x / m
        have hcR : c < R := by
          dsimp [c]
          exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hxlt)
        have hclo : c * m ≤ x := Nat.div_mul_le_self x m
        have hchi : x < (c + 1) * m := by
          dsimp [c]
          simpa [Nat.mul_comm] using Nat.lt_mul_div_succ x hm
        rw [Finset.sum_eq_single c]
        · simp [hclo, hchi]
        · intro b hb hbc
          have hfalse : ¬(b * m ≤ x ∧ x < (b + 1) * m) := by
            rintro ⟨hblo, hbhi⟩
            apply hbc
            dsimp [c]
            exact (Nat.div_eq_of_lt_le hblo hbhi).symm
          simp [hfalse]
        · intro hcnot
          exact (hcnot (Finset.mem_range.mpr hcR)).elim
      _ = C.card := by simp
  have hrange : (Finset.range R).Nonempty := by simp [hR.ne']
  obtain ⟨c, hcRange, hcmax⟩ :=
    Finset.exists_max_image (Finset.range R) (fun c => (D c).card) hrange
  have hlarge : C.card ≤ R * (D c).card := by
    have havg := Finset.sum_le_card_nsmul (Finset.range R)
      (fun b => (D b).card) ((D c).card) hcmax
    rw [hsum] at havg
    simpa using havg
  let B : Finset ℕ := (D c).image (fun x => x - c * m)
  have hinj : Set.InjOn (fun x : ℕ => x - c * m) (D c : Set ℕ) := by
    intro x hx y hy hxy
    have hxlo := (Finset.mem_filter.mp hx).2.1
    have hylo := (Finset.mem_filter.mp hy).2.1
    change x - c * m = y - c * m at hxy
    calc
      x = (x - c * m) + c * m := (Nat.sub_add_cancel hxlo).symm
      _ = (y - c * m) + c * m := by rw [hxy]
      _ = y := Nat.sub_add_cancel hylo
  have hcardB : B.card = (D c).card := Finset.card_image_iff.mpr hinj
  refine ⟨c, Finset.mem_range.mp hcRange, B, ?_, ?_⟩
  · rwa [hcardB]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨z, hzD, rfl⟩ := hx
    have hz := Finset.mem_filter.mp hzD
    refine ⟨?_, ?_⟩
    · have hzlo := hz.2.1
      rw [Nat.sub_lt_iff_lt_add' hzlo]
      simpa [add_mul, Nat.add_comm] using hz.2.2
    · have hzlo := hz.2.1
      rw [Nat.add_sub_of_le hzlo]
      exact hz.1

end

end Erdos254.DenseChunk


/-! ## ZModParseval.lean -/

namespace Erdos254.ZModParseval

open Finset AddChar
open scoped BigOperators ComplexConjugate
open ZMod

noncomputable section

variable {N : ℕ} [NeZero N]

private lemma character_sum (t : ZMod N) :
    ∑ k : ZMod N, stdAddChar (t * k) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- Parseval's identity for the unnormalized DFT on `ZMod N`. -/
theorem dft_energy (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, starRingEnd ℂ (𝓕 Φ k) * 𝓕 Φ k =
      (N : ℂ) * ∑ j : ZMod N, starRingEnd ℂ (Φ j) * Φ j := by
  simp only [dft_apply, map_sum, map_mul, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hchar (x y i : ZMod N) :
      starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x)) =
        stdAddChar ((y - i) * x) := by
    rw [← inv_apply_eq_conj, ← map_neg_eq_inv, ← map_add_eq_mul]
    congr 1
    ring
  have hinner (y i : ZMod N) :
      (∑ x : ZMod N,
        starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) =
        if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    calc
      _ = ∑ x : ZMod N, (starRingEnd ℂ (Φ y) * Φ i) *
          (starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x))) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          ∑ x : ZMod N, stdAddChar ((y - i) * x) := by
        simp_rw [hchar]
        rw [Finset.mul_sum]
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          (if y - i = 0 then (N : ℂ) else 0) := by
        rw [character_sum]
      _ = if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
        simp only [sub_eq_zero]
        by_cases h : y = i <;> simp [h]
        ring
  have hswap (y : ZMod N) :
      (∑ x : ZMod N, ∑ i : ZMod N,
        starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) =
      ∑ i : ZMod N,
        if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner y i
  simp_rw [hswap]
  simp

/-- Fourier transform of the DFT energy is cyclic autocorrelation. -/
theorem dft_energy_character (Φ : ZMod N → ℂ) (n : ZMod N) :
    ∑ k : ZMod N,
      (starRingEnd ℂ (𝓕 Φ k) * 𝓕 Φ k) * stdAddChar (k * n) =
      (N : ℂ) * ∑ j : ZMod N, starRingEnd ℂ (Φ j) * Φ (j + n) := by
  simp only [dft_apply, map_sum, map_mul, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  have hchar (x y i : ZMod N) :
      (starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x))) *
          stdAddChar (x * n) = stdAddChar ((y - i + n) * x) := by
    rw [← inv_apply_eq_conj, ← map_neg_eq_inv, ← map_add_eq_mul,
      ← map_add_eq_mul]
    congr 1
    ring
  have hinner (y i : ZMod N) :
      (∑ x : ZMod N,
        (starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) * stdAddChar (x * n)) =
        if i = y + n then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    calc
      _ = ∑ x : ZMod N, (starRingEnd ℂ (Φ y) * Φ i) *
          ((starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x))) *
            stdAddChar (x * n)) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          ∑ x : ZMod N, stdAddChar ((y - i + n) * x) := by
        simp_rw [hchar]
        rw [Finset.mul_sum]
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          (if y - i + n = 0 then (N : ℂ) else 0) := by
        rw [character_sum]
      _ = if i = y + n then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
        have heq : y - i + n = 0 ↔ i = y + n := by
          constructor <;> intro h
          · linear_combination -h
          · rw [h]
            abel
        simp only [heq]
        by_cases h : i = y + n <;> simp [h]
        ring
  have hswap (y : ZMod N) :
      (∑ x : ZMod N, ∑ i : ZMod N,
        (starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) * stdAddChar (x * n)) =
      ∑ i : ZMod N,
        if i = y + n then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner y i
  simp_rw [hswap]
  simp

/-- Real norm-squared form of Parseval. -/
theorem sum_norm_sq_dft (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖𝓕 Φ k‖ ^ 2 =
      (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  have h := congrArg Complex.re (dft_energy Φ)
  simp only [mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  norm_cast at h

end

end Erdos254.ZModParseval


/-! ## FiniteCyclicSpectral.lean -/

namespace Erdos254.FiniteCyclicSpectral

open MeasureTheory Finset AddChar
open scoped BigOperators ComplexConjugate
open ZMod
open Erdos254.ZModParseval

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

variable {N : ℕ} [NeZero N]

def energy (Φ : ZMod N → ℂ) : ℝ := ∑ j : ZMod N, ‖Φ j‖ ^ 2

def denom (Φ : ZMod N → ℂ) : ℝ := (N : ℝ) * energy Φ

private def spectralWeight (Φ : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  ‖𝓕 Φ k‖ ^ 2 / denom Φ

private lemma sum_spectralWeight (Φ : ZMod N → ℂ) (hE : 0 < energy Φ) :
    ∑ k : ZMod N, spectralWeight Φ k = 1 := by
  rw [show (∑ k : ZMod N, spectralWeight Φ k) =
      (∑ k : ZMod N, ‖𝓕 Φ k‖ ^ 2) / denom Φ by
    simp [spectralWeight, sum_div]]
  rw [sum_norm_sq_dft]
  simp only [denom]
  change ((N : ℝ) * energy Φ) / ((N : ℝ) * energy Φ) = 1
  exact div_self (mul_ne_zero (by exact_mod_cast (NeZero.ne N)) hE.ne')

private def spectralPMF (Φ : ZMod N → ℂ) (hE : 0 < energy Φ) : PMF (ZMod N) :=
  PMF.ofFintype (fun k => ENNReal.ofReal (spectralWeight Φ k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
      unfold spectralWeight denom energy
      positivity)]
    rw [sum_spectralWeight Φ hE, ENNReal.ofReal_one])

private lemma spectralPMF_toReal (Φ : ZMod N → ℂ) (hE : 0 < energy Φ)
    (k : ZMod N) :
    ((spectralPMF Φ hE k).toReal) = spectralWeight Φ k := by
  rw [spectralPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  unfold spectralWeight denom energy
  positivity

private def sourceProbability (Φ : ZMod N → ℂ) (hE : 0 < energy Φ) :
    ProbabilityMeasure (ZMod N) :=
  ⟨(spectralPMF Φ hE).toMeasure, inferInstance⟩

private def spectralProbability (Φ : ZMod N → ℂ) (hE : 0 < energy Φ) :
    ProbabilityMeasure Circle := by
  letI : MeasurableSpace (ZMod N) := ⊤
  exact (sourceProbability Φ hE).map
    (measurable_of_countable (ZMod.toCircle : ZMod N → Circle)).aemeasurable

/-- A nonzero finite cyclic signal has a circle-valued probability spectral
measure. Its Fourier coefficients are normalized cyclic autocorrelations, and
its atom at `1` is the normalized square of the signal sum. -/
theorem exists_cyclic_spectral_probability
    (Φ : ZMod N → ℂ) (hE : 0 < energy Φ) :
    ∃ ν : ProbabilityMeasure Circle,
      (∀ n : ℕ,
        (∫ z : Circle, (z : ℂ) ^ n ∂(ν : Measure Circle)) =
          (energy Φ)⁻¹ • ∑ j : ZMod N,
            starRingEnd ℂ (Φ j) * Φ (j + (n : ZMod N))) ∧
      (ν : Measure Circle).real {(1 : Circle)} =
        ‖∑ j : ZMod N, Φ j‖ ^ 2 / denom Φ := by
  letI : MeasurableSpace (ZMod N) := ⊤
  let p := spectralPMF Φ hE
  let ν₀ := sourceProbability Φ hE
  let ν := spectralProbability Φ hE
  refine ⟨ν, ?_, ?_⟩
  · intro n
    have hpow (k : ZMod N) : ((ZMod.toCircle k : Circle) : ℂ) ^ n =
        stdAddChar (k * (n : ZMod N)) := by
      change (stdAddChar k) ^ n = _
      rw [← stdAddChar.map_nsmul_eq_pow]
      congr 1
      simp [nsmul_eq_mul, mul_comm]
    have hmap : (ν : Measure Circle) =
        Measure.map (ZMod.toCircle : ZMod N → Circle) (p.toMeasure) := rfl
    rw [hmap, integral_map
      (measurable_of_countable (ZMod.toCircle : ZMod N → Circle)).aemeasurable
      (by fun_prop), PMF.integral_eq_sum]
    simp_rw [hpow]
    dsimp only [p]
    simp_rw [spectralPMF_toReal Φ hE]
    have hnorm (k : ZMod N) :
        (((‖𝓕 Φ k‖ ^ 2 : ℝ) : ℂ)) =
          starRingEnd ℂ (𝓕 Φ k) * 𝓕 Φ k := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      ring
    have hnum :
        (∑ k : ZMod N, spectralWeight Φ k •
          stdAddChar (k * (n : ZMod N))) =
        (∑ k : ZMod N,
          (starRingEnd ℂ (𝓕 Φ k) * 𝓕 Φ k) *
            stdAddChar (k * (n : ZMod N))) / ((denom Φ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [spectralWeight, Complex.real_smul, Complex.ofReal_div, hnorm]
      ring
    rw [hnum, dft_energy_character]
    rw [Complex.real_smul]
    unfold denom
    push_cast
    field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast (NeZero.ne N), hE.ne']
  · have hmap : (ν : Measure Circle) =
        Measure.map (ZMod.toCircle : ZMod N → Circle) (p.toMeasure) := rfl
    rw [measureReal_def, hmap, Measure.map_apply_of_aemeasurable
      (measurable_of_countable (ZMod.toCircle : ZMod N → Circle)).aemeasurable
      (MeasurableSet.singleton 1)]
    have hpre : (ZMod.toCircle : ZMod N → Circle) ⁻¹' {(1 : Circle)} = {0} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hk
        apply ZMod.injective_toCircle
        simpa using hk
      · rintro rfl
        simp
    rw [hpre, PMF.toMeasure_apply_singleton p 0 (MeasurableSet.singleton 0)]
    rw [spectralPMF_toReal Φ hE]
    simp only [spectralWeight, ZMod.dft_apply_zero]

end

end Erdos254.FiniteCyclicSpectral


/-! ## CyclicSpectralLimit.lean -/

namespace Erdos254.CyclicSpectralLimit

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
open Erdos254.FiniteCyclicSpectral

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
local instance (j : ℕ) : NeZero (3 * (j + 1)) := ⟨by omega⟩

abbrev M (j : ℕ) : ℕ := 3 * (j + 1)

def correlation (Φ : ∀ j : ℕ, ZMod (M j) → ℂ) (j n : ℕ) : ℂ :=
  (energy (Φ j))⁻¹ • ∑ k : ZMod (M j),
    starRingEnd ℂ (Φ j k) * Φ j (k + (n : ZMod (M j)))

/-- Compactness upgrades exact finite cyclic spectral measures to a genuine
circle spectral measure. Positivity detected by all sufficiently long cyclic
models is inherited by the limiting Fourier coefficients. -/
theorem exists_limit_spectral_probability
    (Φ : ∀ j : ℕ, ZMod (M j) → ℂ)
    (D : Set ℕ) (δ : ℝ) (_hδ : 0 < δ)
    (hE : ∀ j : ℕ, 0 < energy (Φ j))
    (hatom : ∀ j : ℕ,
      δ ≤ ‖∑ k : ZMod (M j), Φ j k‖ ^ 2 / denom (Φ j))
    (_hcorr_nonneg : ∀ j n : ℕ, 0 ≤ (correlation Φ j n).re)
    (hdetect : ∀ j n : ℕ, n < j + 1 → 0 < (correlation Φ j n).re → n ∈ D) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ n : ℕ, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re → n ∈ D := by
  choose ν hνcoeff hνatom using fun j =>
    exists_cyclic_spectral_probability (Φ j) (hE j)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let μ : ProbabilityMeasure Circle := Ultrafilter.extend ν p
  have hlim : Tendsto ν (p : Filter ℕ) (𝓝 μ) := by
    exact ultrafilter_extend_eq_iff.mp rfl
  have hatomENN : ∀ j : ℕ,
      ENNReal.ofReal δ ≤ (ν j : Measure Circle) {(1 : Circle)} := by
    intro j
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [hνatom j]
    exact hatom j
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hlim (isClosed_singleton : IsClosed ({(1 : Circle)} : Set Circle))
  have hbounded : IsBoundedUnder (· ≤ ·) (p : Filter ℕ)
      (fun j => (ν j : Measure Circle) {(1 : Circle)}) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    exact Filter.Eventually.of_forall fun j => by
      calc
        (ν j : Measure Circle) {(1 : Circle)} ≤
            (ν j : Measure Circle) Set.univ := measure_mono (by simp)
        _ = 1 := measure_univ
  have hlower : ENNReal.ofReal δ ≤
      (p : Filter ℕ).limsup (fun j => (ν j : Measure Circle) {(1 : Circle)}) := by
    apply Filter.le_limsup_of_frequently_le (hu_le := hbounded)
    exact (Filter.Eventually.of_forall hatomENN).frequently
  have hμatomENN : ENNReal.ofReal δ ≤ (μ : Measure Circle) {(1 : Circle)} :=
    hlower.trans hport
  have hμatom : δ ≤ (μ : Measure Circle).real {(1 : Circle)} := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hμatomENN
  refine ⟨μ, hμatom, ?_⟩
  intro n hnpos
  let f : ContinuousMap Circle ℂ := ⟨fun z => (z : ℂ) ^ n, by fun_prop⟩
  let fb : BoundedContinuousFunction Circle ℂ := BoundedContinuousFunction.mkOfCompact f
  have hint : Tendsto
      (fun j => ∫ z : Circle, (z : ℂ) ^ n ∂(ν j : Measure Circle))
      (p : Filter ℕ)
      (𝓝 (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle))) := by
    have hall := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
    simpa [fb, f] using hall fb
  have hcorr_lim : Tendsto (fun j => correlation Φ j n) (p : Filter ℕ)
      (𝓝 (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle))) := by
    apply hint.congr'
    exact Filter.Eventually.of_forall (fun j => hνcoeff j n)
  have hrelim := (Complex.continuous_re.tendsto _).comp hcorr_lim
  have hpos_event : ∀ᶠ j : ℕ in (p : Filter ℕ), 0 < (correlation Φ j n).re :=
    (tendsto_order.1 hrelim).1 0 hnpos
  have hlong : ∀ᶠ j : ℕ in (p : Filter ℕ), n < j + 1 := by
    apply hp
    exact eventually_atTop.2 ⟨n, by omega⟩
  have hboth := hpos_event.and hlong
  obtain ⟨j, hjpos, hjlong⟩ := hboth.exists
  exact hdetect j n hjlong hjpos

/-- Shifted finite-embedding variant: if every positive short cyclic correlation
translates by `q j` into `S`, then the positivity set of one limiting spectral
measure is finitely embeddable in `S`. -/
theorem exists_limit_spectral_probability_finitely_embedded
    (Φ : ∀ j : ℕ, ZMod (M j) → ℂ)
    (q : ℕ → ℕ) (S : Set ℕ) (δ : ℝ)
    (hE : ∀ j : ℕ, 0 < energy (Φ j))
    (hatom : ∀ j : ℕ,
      δ ≤ ‖∑ k : ZMod (M j), Φ j k‖ ^ 2 / denom (Φ j))
    (hdetect : ∀ j n : ℕ, n < j + 1 →
      0 < (correlation Φ j n).re → n + q j ∈ S) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ F : Finset ℕ,
        (∀ n ∈ F, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re) →
        ∃ r : ℕ, ∀ n ∈ F, n + r ∈ S := by
  choose ν hνcoeff hνatom using fun j =>
    exists_cyclic_spectral_probability (Φ j) (hE j)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let μ : ProbabilityMeasure Circle := Ultrafilter.extend ν p
  have hlim : Tendsto ν (p : Filter ℕ) (𝓝 μ) :=
    ultrafilter_extend_eq_iff.mp rfl
  have hatomENN : ∀ j : ℕ,
      ENNReal.ofReal δ ≤ (ν j : Measure Circle) {(1 : Circle)} := by
    intro j
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [hνatom j]
    exact hatom j
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hlim (isClosed_singleton : IsClosed ({(1 : Circle)} : Set Circle))
  have hbounded : IsBoundedUnder (· ≤ ·) (p : Filter ℕ)
      (fun j => (ν j : Measure Circle) {(1 : Circle)}) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    exact Filter.Eventually.of_forall fun j => by
      calc
        (ν j : Measure Circle) {(1 : Circle)} ≤
            (ν j : Measure Circle) Set.univ := measure_mono (by simp)
        _ = 1 := measure_univ
  have hlower : ENNReal.ofReal δ ≤
      (p : Filter ℕ).limsup (fun j => (ν j : Measure Circle) {(1 : Circle)}) := by
    apply Filter.le_limsup_of_frequently_le (hu_le := hbounded)
    exact (Filter.Eventually.of_forall hatomENN).frequently
  have hμatomENN : ENNReal.ofReal δ ≤ (μ : Measure Circle) {(1 : Circle)} :=
    hlower.trans hport
  have hμatom : δ ≤ (μ : Measure Circle).real {(1 : Circle)} := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hμatomENN
  have hcoefflim (n : ℕ) : Tendsto (fun j => correlation Φ j n) (p : Filter ℕ)
      (𝓝 (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle))) := by
    let f : ContinuousMap Circle ℂ := ⟨fun z => (z : ℂ) ^ n, by fun_prop⟩
    let fb : BoundedContinuousFunction Circle ℂ := BoundedContinuousFunction.mkOfCompact f
    have hall := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
    have hint : Tendsto
        (fun j => ∫ z : Circle, (z : ℂ) ^ n ∂(ν j : Measure Circle))
        (p : Filter ℕ)
        (𝓝 (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle))) := by
      simpa [fb, f] using hall fb
    apply hint.congr'
    exact Filter.Eventually.of_forall (fun j => hνcoeff j n)
  refine ⟨μ, hμatom, ?_⟩
  intro F hF
  have hpos : ∀ᶠ j : ℕ in (p : Filter ℕ),
      ∀ n ∈ F, 0 < (correlation Φ j n).re := by
    rw [Finset.eventually_all]
    intro n hn
    have hrelim := (Complex.continuous_re.tendsto _).comp (hcoefflim n)
    exact (tendsto_order.1 hrelim).1 0 (hF n hn)
  let R : ℕ := ∑ n ∈ F, n
  have hlong : ∀ᶠ j : ℕ in (p : Filter ℕ), R < j + 1 := by
    apply hp
    exact eventually_atTop.2 ⟨R, by omega⟩
  obtain ⟨j, hjpos, hjlong⟩ := (hpos.and hlong).exists
  refine ⟨q j, ?_⟩
  intro n hn
  apply hdetect j n
  · have hnR : n ≤ R := by
      dsimp [R]
      exact Finset.single_le_sum (s := F) (f := fun m : ℕ => m)
        (fun _ _ => Nat.zero_le _) hn
    omega
  · exact hjpos n hn

end

end Erdos254.CyclicSpectralLimit


/-! ## IndicatorCyclicLimit.lean -/

namespace Erdos254.IndicatorCyclicLimit

open Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
open Erdos254.FiniteCyclicSpectral Erdos254.CyclicSpectralLimit

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
local instance (j : ℕ) : NeZero (M j) := ⟨by simp [M]⟩

/-- Indicators of increasingly long finite cyclic models yield a limiting
spectral measure. Any short difference forced by two occupied cyclic sites is
then present in the limiting positivity set. -/
theorem exists_spectral_probability_of_cyclic_indicators
    (P : ∀ j : ℕ, Finset (ZMod (M j)))
    (D : Set ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hP : ∀ j : ℕ, (P j).Nonempty)
    (hdensity : ∀ j : ℕ, δ ≤ (P j).card / (M j : ℝ))
    (hpair : ∀ j n : ℕ, n < j + 1 →
      ∀ k : ZMod (M j), k ∈ P j → k + (n : ZMod (M j)) ∈ P j → n ∈ D) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ n : ℕ, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re → n ∈ D := by
  let Φ : ∀ j : ℕ, ZMod (M j) → ℂ := fun j k => if k ∈ P j then 1 else 0
  have henergy (j : ℕ) : energy (Φ j) = (P j).card := by
    unfold energy
    calc
      (∑ k : ZMod (M j), ‖Φ j k‖ ^ 2) =
          ∑ k : ZMod (M j), if k ∈ P j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k ∈ P j <;> simp [Φ, h]
      _ = ∑ k ∈ P j, (1 : ℝ) := by
        rw [show (∑ k : ZMod (M j), if k ∈ P j then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.univ, if k ∈ P j then (1 : ℝ) else 0 by rfl]
        rw [Finset.sum_ite_mem]
        simp
      _ = (P j).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum (j : ℕ) : ∑ k : ZMod (M j), Φ j k = ((P j).card : ℂ) := by
    calc
      (∑ k : ZMod (M j), Φ j k) =
          ∑ k : ZMod (M j), if k ∈ P j then (1 : ℂ) else 0 := by rfl
      _ = ∑ k ∈ P j, (1 : ℂ) := by
        rw [show (∑ k : ZMod (M j), if k ∈ P j then (1 : ℂ) else 0) =
          ∑ k ∈ Finset.univ, if k ∈ P j then (1 : ℂ) else 0 by rfl]
        rw [Finset.sum_ite_mem]
        simp
      _ = ((P j).card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hE : ∀ j : ℕ, 0 < energy (Φ j) := by
    intro j
    rw [henergy]
    exact_mod_cast (P j).card_pos.mpr (hP j)
  have hatom : ∀ j : ℕ,
      δ ≤ ‖∑ k : ZMod (M j), Φ j k‖ ^ 2 / denom (Φ j) := by
    intro j
    rw [hsum]
    unfold denom
    rw [henergy]
    rw [Complex.norm_natCast]
    have hcard : (0 : ℝ) < (P j).card := by
      exact_mod_cast (P j).card_pos.mpr (hP j)
    calc
      δ ≤ (P j).card / (M j : ℝ) := hdensity j
      _ = ((P j).card : ℝ) ^ 2 /
          ((M j : ℝ) * (P j).card) := by field_simp
  have hcorr : ∀ j n : ℕ, 0 ≤ (correlation Φ j n).re := by
    intro j n
    unfold correlation
    rw [henergy]
    simp [Φ, Complex.real_smul]
    apply mul_nonneg (inv_nonneg.mpr (by positivity))
    apply Finset.sum_nonneg
    intro i hi
    split_ifs <;> norm_num
  have hdetect : ∀ j n : ℕ, n < j + 1 →
      0 < (correlation Φ j n).re → n ∈ D := by
    intro j n hn hpos
    have hne : (∑ k : ZMod (M j),
        starRingEnd ℂ (Φ j k) * Φ j (k + (n : ZMod (M j)))) ≠ 0 := by
      intro hz
      have : correlation Φ j n = 0 := by
        unfold correlation
        rw [hz, smul_zero]
      rw [this] at hpos
      simp at hpos
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) hne
    simp only [Finset.mem_univ] at hk
    have hkP : k ∈ P j := by
      by_contra h
      simp [Φ, h] at hkne
    have hknP : k + (n : ZMod (M j)) ∈ P j := by
      by_contra h
      simp [Φ, h] at hkne
    exact hpair j n hn k hkP hknP
  exact exists_limit_spectral_probability Φ D δ hδ hE hatom hcorr hdetect

/-- Shifted finite-embedding form for cyclic indicators. -/
theorem exists_spectral_probability_of_cyclic_indicators_finitely_embedded
    (P : ∀ j : ℕ, Finset (ZMod (M j)))
    (q : ℕ → ℕ) (S : Set ℕ) (δ : ℝ)
    (hP : ∀ j : ℕ, (P j).Nonempty)
    (hdensity : ∀ j : ℕ, δ ≤ (P j).card / (M j : ℝ))
    (hpair : ∀ j n : ℕ, n < j + 1 →
      ∀ k : ZMod (M j), k ∈ P j → k + (n : ZMod (M j)) ∈ P j →
        n + q j ∈ S) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ F : Finset ℕ,
        (∀ n ∈ F, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re) →
        ∃ r : ℕ, ∀ n ∈ F, n + r ∈ S := by
  let Φ : ∀ j : ℕ, ZMod (M j) → ℂ := fun j k => if k ∈ P j then 1 else 0
  have henergy (j : ℕ) : energy (Φ j) = (P j).card := by
    unfold energy
    calc
      (∑ k : ZMod (M j), ‖Φ j k‖ ^ 2) =
          ∑ k : ZMod (M j), if k ∈ P j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : k ∈ P j <;> simp [Φ, h]
      _ = ∑ k ∈ P j, (1 : ℝ) := by
        rw [show (∑ k : ZMod (M j), if k ∈ P j then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.univ, if k ∈ P j then (1 : ℝ) else 0 by rfl]
        rw [Finset.sum_ite_mem]
        simp
      _ = (P j).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum (j : ℕ) : ∑ k : ZMod (M j), Φ j k = ((P j).card : ℂ) := by
    calc
      (∑ k : ZMod (M j), Φ j k) =
          ∑ k : ZMod (M j), if k ∈ P j then (1 : ℂ) else 0 := by rfl
      _ = ∑ k ∈ P j, (1 : ℂ) := by
        rw [show (∑ k : ZMod (M j), if k ∈ P j then (1 : ℂ) else 0) =
          ∑ k ∈ Finset.univ, if k ∈ P j then (1 : ℂ) else 0 by rfl]
        rw [Finset.sum_ite_mem]
        simp
      _ = ((P j).card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hE : ∀ j : ℕ, 0 < energy (Φ j) := by
    intro j
    rw [henergy]
    exact_mod_cast (P j).card_pos.mpr (hP j)
  have hatom : ∀ j : ℕ,
      δ ≤ ‖∑ k : ZMod (M j), Φ j k‖ ^ 2 / denom (Φ j) := by
    intro j
    rw [hsum]
    unfold denom
    rw [henergy, Complex.norm_natCast]
    have hcard : (0 : ℝ) < (P j).card := by
      exact_mod_cast (P j).card_pos.mpr (hP j)
    calc
      δ ≤ (P j).card / (M j : ℝ) := hdensity j
      _ = ((P j).card : ℝ) ^ 2 /
          ((M j : ℝ) * (P j).card) := by field_simp
  have hdetect : ∀ j n : ℕ, n < j + 1 →
      0 < (correlation Φ j n).re → n + q j ∈ S := by
    intro j n hn hpos
    have hne : (∑ k : ZMod (M j),
        starRingEnd ℂ (Φ j k) * Φ j (k + (n : ZMod (M j)))) ≠ 0 := by
      intro hz
      have : correlation Φ j n = 0 := by
        unfold correlation
        rw [hz, smul_zero]
      rw [this] at hpos
      simp at hpos
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) hne
    simp only [Finset.mem_univ] at hk
    have hkP : k ∈ P j := by
      by_contra h
      simp [Φ, h] at hkne
    have hknP : k + (n : ZMod (M j)) ∈ P j := by
      by_contra h
      simp [Φ, h] at hkne
    exact hpair j n hn k hkP hknP
  exact exists_limit_spectral_probability_finitely_embedded Φ q S δ hE hatom hdetect

end

end Erdos254.IndicatorCyclicLimit


/-! ## FiniteBlockSpectral.lean -/

namespace Erdos254.FiniteBlockSpectral

open MeasureTheory
open scoped BigOperators
open Erdos254.CyclicSpectralLimit Erdos254.IndicatorCyclicLimit

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
local instance (j : ℕ) : NeZero (M j) := ⟨by simp [M]⟩

private def embedBlock (j x : ℕ) : ZMod (M j) := (j + 1 + x : ℕ)

/-- Dense finite blocks whose ordinary positive differences lie in `D` produce
a spectral probability measure whose positive Fourier coefficients lie in `D`. -/
theorem exists_spectral_probability_of_dense_blocks
    (B : ℕ → Finset ℕ) (D : Set ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hBbound : ∀ j x : ℕ, x ∈ B j → x < j + 1)
    (hBnonempty : ∀ j : ℕ, (B j).Nonempty)
    (hdensity : ∀ j : ℕ, δ ≤ (B j).card / (M j : ℝ))
    (hdiff : ∀ j x y n : ℕ,
      x ∈ B j → y ∈ B j → y = x + n → n ∈ D) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ n : ℕ, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re → n ∈ D := by
  let P : ∀ j : ℕ, Finset (ZMod (M j)) := fun j =>
    (B j).image (embedBlock j)
  have hinj (j : ℕ) : Set.InjOn (embedBlock j) (B j : Set ℕ) := by
    intro x hx y hy hxy
    have hxlt : j + 1 + x < M j := by
      have := hBbound j x hx
      simp only [M]
      omega
    have hylt : j + 1 + y < M j := by
      have := hBbound j y hy
      simp only [M]
      omega
    have hv := congrArg ZMod.val hxy
    change ((j + 1 + x : ℕ) : ZMod (M j)).val =
      ((j + 1 + y : ℕ) : ZMod (M j)).val at hv
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
    omega
  have hcard (j : ℕ) : (P j).card = (B j).card := by
    apply Finset.card_image_iff.mpr
    exact hinj j
  have hP : ∀ j : ℕ, (P j).Nonempty := by
    intro j
    obtain ⟨x, hx⟩ := hBnonempty j
    exact ⟨embedBlock j x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hPdensity : ∀ j : ℕ, δ ≤ (P j).card / (M j : ℝ) := by
    intro j
    rw [hcard]
    exact hdensity j
  have hpair : ∀ j n : ℕ, n < j + 1 →
      ∀ k : ZMod (M j), k ∈ P j → k + (n : ZMod (M j)) ∈ P j → n ∈ D := by
    intro j n hn k hk hkn
    rw [Finset.mem_image] at hk hkn
    obtain ⟨x, hxB, rfl⟩ := hk
    obtain ⟨y, hyB, hEq⟩ := hkn
    have hxlt := hBbound j x hxB
    have hylt := hBbound j y hyB
    have hleftlt : j + 1 + x + n < M j := by
      simp only [M]
      omega
    have hyembedlt : j + 1 + y < M j := by
      simp only [M]
      omega
    have hcast : ((j + 1 + x + n : ℕ) : ZMod (M j)) =
        ((j + 1 + y : ℕ) : ZMod (M j)) := by
      simpa [embedBlock, Nat.cast_add] using hEq.symm
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hleftlt,
      ZMod.val_natCast_of_lt hyembedlt] at hv
    apply hdiff j x y n hxB hyB
    omega
  exact exists_spectral_probability_of_cyclic_indicators P D δ hδ hP hPdensity hpair

/-- Shifted finite-embedding version for ordinary finite blocks. -/
theorem exists_spectral_probability_of_dense_blocks_finitely_embedded
    (B : ℕ → Finset ℕ) (q : ℕ → ℕ) (S : Set ℕ) (δ : ℝ)
    (hBbound : ∀ j x : ℕ, x ∈ B j → x < j + 1)
    (hBnonempty : ∀ j : ℕ, (B j).Nonempty)
    (hdensity : ∀ j : ℕ, δ ≤ (B j).card / (M j : ℝ))
    (hdiff : ∀ j x y n : ℕ,
      x ∈ B j → y ∈ B j → y = x + n → n + q j ∈ S) :
    ∃ μ : ProbabilityMeasure Circle,
      δ ≤ (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ F : Finset ℕ,
        (∀ n ∈ F, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re) →
        ∃ r : ℕ, ∀ n ∈ F, n + r ∈ S := by
  let P : ∀ j : ℕ, Finset (ZMod (M j)) := fun j =>
    (B j).image (embedBlock j)
  have hinj (j : ℕ) : Set.InjOn (embedBlock j) (B j : Set ℕ) := by
    intro x hx y hy hxy
    have hxlt : j + 1 + x < M j := by
      have := hBbound j x hx
      simp only [M]
      omega
    have hylt : j + 1 + y < M j := by
      have := hBbound j y hy
      simp only [M]
      omega
    have hv := congrArg ZMod.val hxy
    change ((j + 1 + x : ℕ) : ZMod (M j)).val =
      ((j + 1 + y : ℕ) : ZMod (M j)).val at hv
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
    omega
  have hcard (j : ℕ) : (P j).card = (B j).card := by
    apply Finset.card_image_iff.mpr
    exact hinj j
  have hP : ∀ j : ℕ, (P j).Nonempty := by
    intro j
    obtain ⟨x, hx⟩ := hBnonempty j
    exact ⟨embedBlock j x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hPdensity : ∀ j : ℕ, δ ≤ (P j).card / (M j : ℝ) := by
    intro j
    rw [hcard]
    exact hdensity j
  have hpair : ∀ j n : ℕ, n < j + 1 →
      ∀ k : ZMod (M j), k ∈ P j → k + (n : ZMod (M j)) ∈ P j →
        n + q j ∈ S := by
    intro j n hn k hk hkn
    rw [Finset.mem_image] at hk hkn
    obtain ⟨x, hxB, rfl⟩ := hk
    obtain ⟨y, hyB, hEq⟩ := hkn
    have hxlt := hBbound j x hxB
    have hylt := hBbound j y hyB
    have hleftlt : j + 1 + x + n < M j := by
      simp only [M]
      omega
    have hyembedlt : j + 1 + y < M j := by
      simp only [M]
      omega
    have hcast : ((j + 1 + x + n : ℕ) : ZMod (M j)) =
        ((j + 1 + y : ℕ) : ZMod (M j)) := by
      simpa [embedBlock, Nat.cast_add] using hEq.symm
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hleftlt,
      ZMod.val_natCast_of_lt hyembedlt] at hv
    apply hdiff j x y n hxB hyB
    omega
  exact exists_spectral_probability_of_cyclic_indicators_finitely_embedded
    P q S δ hP hPdensity hpair

end

end Erdos254.FiniteBlockSpectral


/-! ## SyndeticCrossSpectralEmbedding.lean -/

namespace Erdos254.SyndeticCrossSpectralEmbedding

open MeasureTheory
open scoped BigOperators
open Erdos254.SyndeticDensityBlocks Erdos254.CrossAlignment Erdos254.DenseChunk
open Erdos254.FiniteBlockSpectral Erdos254.CyclicSpectralLimit

noncomputable section

attribute [local instance] Classical.propDecidable
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- Finite cyclic alignment of two syndetic sets, followed by spectral
compactness, produces a positive-trivial-atom spectral measure whose positivity
set is finitely embeddable in their sumset. -/
theorem exists_cross_spectral_finite_embedding
    (S₀ S₁ : Set ℕ)
    (h₀ : ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ S₀ ∧ s ≤ n ∧ n ≤ s + K)
    (h₁ : ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ S₁ ∧ s ≤ n ∧ n ≤ s + K) :
    ∃ μ : ProbabilityMeasure Circle,
      0 < (μ : Measure Circle).real {(1 : Circle)} ∧
      ∀ F : Finset ℕ,
        (∀ n ∈ F, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re) →
        ∃ r : ℕ, ∀ n ∈ F,
          n + r ∈ {x | ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = x} := by
  obtain ⟨K₀, hS₀⟩ := h₀
  obtain ⟨K₁, hS₁⟩ := h₁
  let Q₀ := K₀ + 1
  let Q₁ := K₁ + 1
  let R := Q₀ * Q₁
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; omega
  have hQ₁ : 0 < Q₁ := by dsimp [Q₁]; omega
  have hR : 0 < R := mul_pos hQ₀ hQ₁
  have hex : ∀ j : ℕ, ∃ q : ℕ, ∃ B : Finset ℕ,
      (∀ x ∈ B, x < j + 1) ∧ B.Nonempty ∧
      (j + 1 ≤ 2 * R * B.card) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ n : ℕ, y = x + n →
        n + q ∈ {z | ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = z} := by
    intro j
    let m := j + 1
    let L := m * R
    let A : Finset ℕ := (Finset.range L).filter (fun x => x ∈ S₀)
    let B₁ : Finset ℕ := (Finset.range L).filter (fun x => x ∈ S₁)
    have hAbound : ∀ x ∈ A, x < L := by
      intro x hx
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hB₁bound : ∀ x ∈ B₁, x < L := by
      intro x hx
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hAcard : m * Q₁ ≤ A.card := by
      have h := card_filter_range_mul_lower S₀ K₀ (m * Q₁) hS₀
      simpa [A, L, R, Q₀, Q₁, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using h
    have hB₁card : m * Q₀ ≤ B₁.card := by
      have h := card_filter_range_mul_lower S₁ K₁ (m * Q₀) hS₁
      simpa [B₁, L, R, Q₀, Q₁, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm] using h
    obtain ⟨q, hq, C, hCcard, hC⟩ :=
      exists_large_exact_sum_fiber A B₁ L (by dsimp [L, m]; positivity)
        hAbound hB₁bound
    have hCbound : ∀ x ∈ C, x < m * R := by
      intro x hx
      have := (hC x hx).1
      exact hAbound x this
    obtain ⟨c, hcR, B, hchunk, hB⟩ :=
      exists_dense_chunk C m R (by dsimp [m]; omega) hR hCbound
    have hmC : m ≤ 2 * C.card := by
      have hlower : (m * Q₁) * (m * Q₀) ≤ A.card * B₁.card :=
        Nat.mul_le_mul hAcard hB₁card
      have htotal : (m * Q₁) * (m * Q₀) ≤ (2 * L) * C.card :=
        hlower.trans hCcard
      have hfactor : 0 < m * R := mul_pos (by dsimp [m]; omega) hR
      apply Nat.le_of_mul_le_mul_left (c := m * R) _ hfactor
      calc
        (m * R) * m = (m * Q₁) * (m * Q₀) := by
          dsimp [R]
          ring
        _ ≤ (2 * L) * C.card := htotal
        _ = (m * R) * (2 * C.card) := by
          dsimp [L]
          ring
    have hmB : m ≤ 2 * R * B.card := by
      exact hmC.trans <| by nlinarith [hchunk]
    have hBnonempty : B.Nonempty := Finset.card_pos.mp (by
      by_contra hnot
      have hc : B.card = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hc] at hmB
      simp at hmB)
    refine ⟨q, B, ?_, hBnonempty, ?_, ?_⟩
    · intro x hx
      exact (hB x hx).1
    · simpa [m] using hmB
    · intro x hx y hy n hyn
      have hxC := (hB x hx).2
      have hyC := (hB y hy).2
      have hxdata := hC (c * m + x) hxC
      have hydata := hC (c * m + y) hyC
      obtain ⟨hxA, b, hbB₁, hxsum⟩ := hxdata
      have hyA := hydata.1
      refine ⟨c * m + y, ?_, b, ?_, ?_⟩
      · exact (Finset.mem_filter.mp hyA).2
      · exact (Finset.mem_filter.mp hbB₁).2
      · omega
  choose q B hBbound hBnonempty hmB hdiff using hex
  let δ : ℝ := 1 / (6 * R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdensity : ∀ j : ℕ, δ ≤ (B j).card / (M j : ℝ) := by
    intro j
    have hm := hmB j
    dsimp [δ]
    simp only [M]
    push_cast
    have hm' : ((j + 1 : ℕ) : ℝ) ≤ 2 * R * (B j).card := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hscaled : 3 * ((j + 1 : ℕ) : ℝ) ≤
        6 * R * ((B j).card : ℝ) := by nlinarith [hm']
    simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
  obtain ⟨μ, hμatom, hembed⟩ :=
    exists_spectral_probability_of_dense_blocks_finitely_embedded
      B q {z | ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = z} δ
      hBbound hBnonempty hdensity
      (fun j x y n hx hy hxy => hdiff j x hx y hy n hxy)
  exact ⟨μ, hδ.trans_le hμatom, hembed⟩

end

end Erdos254.SyndeticCrossSpectralEmbedding


/-! ## AtomicDecomposition.lean -/

namespace Erdos254.AtomicDecomposition

open MeasureTheory

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- The points carrying positive mass for a measure. -/
def atomSet (μ : Measure Circle) : Set Circle := {z | μ {z} ≠ 0}

lemma atomSet_countable (μ : Measure Circle) [SFinite μ] :
    (atomSet μ).Countable := by
  have h := Measure.countable_meas_level_set_pos (μ := μ)
    (g := fun z : Circle => z) measurable_id
  simpa [atomSet, pos_iff_ne_zero] using h

lemma atomSet_measurable (μ : Measure Circle) [SFinite μ] :
    MeasurableSet (atomSet μ) := (atomSet_countable μ).measurableSet

/-- The restriction away from all point masses. -/
def continuousPart (μ : Measure Circle) : Measure Circle :=
  μ.restrict (atomSet μ)ᶜ

instance continuousPart_isFinite (μ : Measure Circle) [IsFiniteMeasure μ] :
    IsFiniteMeasure (continuousPart μ) := by
  unfold continuousPart
  infer_instance

instance continuousPart_noAtoms (μ : Measure Circle) [SFinite μ] :
    NoAtoms (continuousPart μ) := by
  constructor
  intro z
  change (μ.restrict (atomSet μ)ᶜ) {z} = 0
  rw [Measure.restrict_apply (MeasurableSet.singleton z)]
  by_cases hz : μ {z} = 0
  · exact measure_mono_null Set.inter_subset_left hz
  · have hzA : z ∈ atomSet μ := hz
    have hempty : {z} ∩ (atomSet μ)ᶜ = ∅ := by
      ext x
      change (x = z ∧ x ∉ atomSet μ) ↔ False
      constructor
      · rintro ⟨rfl, hnot⟩
        exact hnot hzA
      · exact False.elim
    rw [hempty, measure_empty]

theorem summable_atom_weights (μ : Measure Circle) [IsFiniteMeasure μ] :
    Summable (fun z : atomSet μ => μ.real {(z : Circle)}) := by
  apply summable_of_sum_le (fun _ => measureReal_nonneg)
  intro s
  apply sum_measureReal_le_measureReal_univ
  · intro z hz
    exact MeasurableSet.singleton _
  · intro z hz w hw hzw
    exact Set.disjoint_singleton.mpr (fun h => hzw (Subtype.ext h))

/-- A finite measure is the sum of its restriction to its point-mass set and
an atomless remainder. The atomic integral is explicitly a countable sum. -/
theorem integral_eq_atomic_add_continuous
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (f : Circle → ℂ) (hf : Integrable f μ) :
    (∫ z, f z ∂μ) =
      (∑' z : atomSet μ, μ.real {(z : Circle)} • f z) +
      ∫ z, f z ∂(continuousPart μ) := by
  have hA := atomSet_measurable μ
  have hsplit := Measure.restrict_add_restrict_compl (μ := μ) hA
  calc
    (∫ z, f z ∂μ) =
        ∫ z, f z ∂(μ.restrict (atomSet μ) + μ.restrict (atomSet μ)ᶜ) := by
      rw [hsplit]
    _ = (∫ z, f z ∂(μ.restrict (atomSet μ))) +
        ∫ z, f z ∂(μ.restrict (atomSet μ)ᶜ) :=
      integral_add_measure hf.restrict hf.restrict
    _ = (∑' z : atomSet μ, μ.real {(z : Circle)} • f z) +
        ∫ z, f z ∂(continuousPart μ) := by
      rw [setIntegral_countable f (atomSet_countable μ) hf.restrict]
      rfl

end

end Erdos254.AtomicDecomposition


/-! ## CesaroGeometric.lean -/

namespace Erdos254.CesaroGeometric

open Filter Topology
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Cesàro averages of the powers of a nontrivial point of the complex unit
circle tend to zero. -/
theorem tendsto_cesaro_powers_circle_zero
    (z : Circle) (hz : (z : ℂ) ≠ 1) :
    Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (z : ℂ) ^ n)
      atTop (𝓝 0) := by
  have heps : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded heps
  apply isBoundedUnder_of_eventually_le
    (a := 2 / ‖(z : ℂ) - 1‖)
  filter_upwards [] with N
  dsimp only [Function.comp_apply]
  rw [geom_sum_eq hz]
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖(z : ℂ) ^ N - 1‖ ≤ ‖(z : ℂ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num

/-- The same geometric Cesàro kernel converges to the diagonal indicator. -/
theorem tendsto_cesaro_powers_circle
    (z : Circle) :
    Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, (z : ℂ) ^ n)
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases hz : z = 1
  · subst z
    simp only [Circle.coe_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    symm
    rw [Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne')
  · have hz' : (z : ℂ) ≠ 1 := by
      intro h
      apply hz
      exact Subtype.ext h
    simpa [hz] using tendsto_cesaro_powers_circle_zero z hz'

end

end Erdos254.CesaroGeometric


/-! ## AtomlessWiener.lean -/

namespace Erdos254.AtomlessWiener

open Filter Topology MeasureTheory
open scoped BigOperators

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

private def kernel (N : ℕ) (p : Circle × Circle) : ℂ :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, ((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n

private lemma kernel_continuous (N : ℕ) : Continuous (kernel N) := by
  unfold kernel
  fun_prop

private lemma norm_kernel_le_one (N : ℕ) (p : Circle × Circle) :
    ‖kernel N p‖ ≤ 1 := by
  by_cases hN : N = 0
  · subst N
    simp [kernel]
  have hsum : ‖∑ n ∈ Finset.range N, ((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n‖ ≤ N := by
    calc
      ‖∑ n ∈ Finset.range N, ((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n‖ ≤
          ∑ n ∈ Finset.range N, ‖((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n‖ :=
        norm_sum_le _ _
      _ = N := by simp
  rw [kernel, norm_smul]
  calc
    ‖(N : ℝ)⁻¹‖ * ‖∑ n ∈ Finset.range N,
        ((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n‖ ≤ ‖(N : ℝ)⁻¹‖ * N :=
      mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = 1 := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (by exact_mod_cast hN)

private def coeff (μ : Measure Circle) (n : ℕ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ n ∂μ

private lemma integral_ratio_pow
    (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ p : Circle × Circle, (((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n) ∂(μ.prod μ)) =
      starRingEnd ℂ (coeff μ n) * coeff μ n := by
  have hfun : (fun p : Circle × Circle =>
      (((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n)) =
      (fun p => starRingEnd ℂ ((p.1 : ℂ) ^ n) * (p.2 : ℂ) ^ n) := by
    funext p
    change (((p.1 : ℂ)⁻¹ * (p.2 : ℂ)) ^ n) = _
    have hz : (p.1 : ℂ)⁻¹ = starRingEnd ℂ (p.1 : ℂ) :=
      Circle.coe_inv_eq_conj p.1
    rw [hz, mul_pow, map_pow]
  rw [hfun]
  have hp := integral_prod_mul (μ := μ) (ν := μ)
    (fun z : Circle => starRingEnd ℂ ((z : ℂ) ^ n))
    (fun z : Circle => (z : ℂ) ^ n)
  rw [integral_conj] at hp
  exact hp

private lemma integral_kernel_eq
    (μ : Measure Circle) [IsFiniteMeasure μ] (N : ℕ) :
    (∫ p : Circle × Circle, kernel N p ∂(μ.prod μ)) =
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖coeff μ n‖ ^ 2 : ℝ) : ℂ) := by
  unfold kernel
  rw [integral_smul]
  have hint : ∀ n ∈ Finset.range N,
      Integrable (fun p : Circle × Circle =>
        (((p.1⁻¹ * p.2 : Circle) : ℂ) ^ n)) (μ.prod μ) := by
    intro n hn
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall (by intro p; simp)
  rw [integral_finsetSum _ hint]
  simp_rw [integral_ratio_pow μ]
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For an atomless finite measure on the circle, the integral of the Cesàro
geometric kernel on the square tends to zero. This is the dominated-convergence
core of Wiener's lemma. -/
theorem tendsto_integral_cesaro_kernel_atomless
    (μ : Measure Circle) [IsFiniteMeasure μ] [NoAtoms μ] :
    Tendsto (fun N : ℕ => ∫ p : Circle × Circle, kernel N p ∂(μ.prod μ))
      atTop (𝓝 0) := by
  have hdiag : (μ.prod μ) (Set.diagonal Circle) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    simp [Set.diagonal]
  have ht := tendsto_integral_of_dominated_convergence
    (μ := μ.prod μ) (F := kernel) (f := fun _ => (0 : ℂ)) (fun _ => (1 : ℝ))
    (fun N => (kernel_continuous N).aestronglyMeasurable)
    (integrable_const 1)
    (fun N => Filter.Eventually.of_forall (norm_kernel_le_one N))
    (by
      have hne : ∀ᵐ p : Circle × Circle ∂(μ.prod μ), p.1 ≠ p.2 := by
        apply ae_iff.mpr
        simpa [Set.diagonal] using hdiag
      filter_upwards [hne] with p hp
      have hq : p.1⁻¹ * p.2 ≠ (1 : Circle) := by
        intro h
        apply hp
        simpa only [inv_mul_eq_one] using h
      simpa [kernel, hq] using
        Erdos254.CesaroGeometric.tendsto_cesaro_powers_circle (p.1⁻¹ * p.2))
  simpa using ht

/-- Atomless Wiener's lemma: the squared moduli of the Fourier coefficients of
an atomless finite circle measure have Cesàro mean zero. -/
theorem tendsto_cesaro_sq_fourier_atomless
    (μ : Measure Circle) [IsFiniteMeasure μ] [NoAtoms μ] :
    Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ‖∫ z : Circle, (z : ℂ) ^ n ∂μ‖ ^ 2)
      atTop (𝓝 0) := by
  have ht := tendsto_integral_cesaro_kernel_atomless μ
  have hc : Tendsto
      (fun N : ℕ => (((N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, ‖coeff μ n‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
    apply ht.congr'
    exact Filter.Eventually.of_forall (integral_kernel_eq μ)
  have hre := (Complex.continuous_re.tendsto 0).comp hc
  change Tendsto
    (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖coeff μ n‖ ^ 2)
    atTop (𝓝 0) at hre
  simpa [coeff] using hre

end

end Erdos254.AtomlessWiener


/-! ## SpectralWienerDecomposition.lean -/

namespace Erdos254.SpectralWienerDecomposition

open Filter Topology MeasureTheory
open scoped BigOperators
open Erdos254.AtomicDecomposition

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- The pure-point Fourier part of a finite circle measure. -/
def atomicCoeff (μ : Measure Circle) (n : ℕ) : ℂ :=
  ∑' z : atomSet μ, μ.real {(z : Circle)} • ((z : Circle) : ℂ) ^ n

/-- The Fourier coefficient of the atomless remainder. -/
def continuousCoeff (μ : Measure Circle) (n : ℕ) : ℂ :=
  ∫ z : Circle, (z : ℂ) ^ n ∂(continuousPart μ)

private lemma integrable_pow (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun z : Circle => (z : ℂ) ^ n) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (by intro z; simp)

lemma coeff_eq_atomic_add_continuous
    (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ z : Circle, (z : ℂ) ^ n ∂μ) = atomicCoeff μ n + continuousCoeff μ n := by
  simpa [atomicCoeff, continuousCoeff] using
    integral_eq_atomic_add_continuous μ (fun z : Circle => (z : ℂ) ^ n)
      (integrable_pow μ n)

lemma tendsto_cesaro_sq_re_continuousCoeff
    (μ : Measure Circle) [IsFiniteMeasure μ] :
    Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.range N, (continuousCoeff μ n).re ^ 2)
      atTop (𝓝 0) := by
  have htop := Erdos254.AtomlessWiener.tendsto_cesaro_sq_fourier_atomless
    (continuousPart μ)
  apply Filter.Tendsto.squeeze tendsto_const_nhds htop
  · intro N
    positivity
  · intro N
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro n hn
    change (continuousCoeff μ n).re ^ 2 ≤ ‖continuousCoeff μ n‖ ^ 2
    rw [sq_le_sq]
    simpa only [abs_of_nonneg (norm_nonneg _)] using
      Complex.abs_re_le_norm (continuousCoeff μ n)

lemma summable_atomic_terms (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    Summable (fun z : atomSet μ =>
      μ.real {(z : Circle)} • ((z : Circle) : ℂ) ^ n) := by
  apply Summable.of_norm
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
    summable_atom_weights μ

lemma atomicCoeff_zero_re (μ : Measure Circle) [IsFiniteMeasure μ] :
    (atomicCoeff μ 0).re = ∑' z : atomSet μ, μ.real {(z : Circle)} := by
  unfold atomicCoeff
  simp only [pow_zero, Complex.real_smul, mul_one]
  change Complex.reCLM (∑' z : atomSet μ,
    ((μ.real {(z : Circle)} : ℝ) : ℂ)) = _
  have hs : Summable (fun z : atomSet μ =>
      ((μ.real {(z : Circle)} : ℝ) : ℂ)) := by
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.summable (summable_atom_weights μ)
  rw [Complex.reCLM.map_tsum hs]
  simp

lemma singleton_one_mass_le_atomicCoeff_zero
    (μ : Measure Circle) [IsFiniteMeasure μ] :
    μ.real {(1 : Circle)} ≤ (atomicCoeff μ 0).re := by
  rw [atomicCoeff_zero_re]
  by_cases h1 : μ {(1 : Circle)} = 0
  · rw [measureReal_def, h1, ENNReal.toReal_zero]
    exact tsum_nonneg (fun _ => measureReal_nonneg)
  · let z1 : atomSet μ := ⟨1, h1⟩
    exact (summable_atom_weights μ).le_tsum z1
      (fun _ _ => measureReal_nonneg)

/-- The atomic Fourier series is uniformly approximable in the time variable
by one finite set of atoms. -/
theorem exists_finite_atomic_approximation
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (atomSet μ), ∀ n : ℕ,
      ‖atomicCoeff μ n -
        ∑ z ∈ F, μ.real {(z : Circle)} • ((z : Circle) : ℂ) ^ n‖ < ε := by
  let w : atomSet μ → ℝ := fun z => μ.real {(z : Circle)}
  have hw : Summable w := summable_atom_weights μ
  have ht := tendsto_tsum_compl_atTop_zero w
  have hevent := (tendsto_order.1 ht).2 ε hε
  obtain ⟨F₀, hF₀⟩ := eventually_atTop.1 hevent
  refine ⟨F₀, ?_⟩
  intro n
  let f : atomSet μ → ℂ := fun z =>
    μ.real {(z : Circle)} • ((z : Circle) : ℂ) ^ n
  have hf : Summable f := summable_atomic_terms μ n
  have hsplit := hf.sum_add_tsum_subtype_compl F₀
  have hatomic : atomicCoeff μ n = ∑' z, f z := by
    unfold atomicCoeff
    congr 1
  have hdiff : atomicCoeff μ n - ∑ z ∈ F₀, f z =
      ∑' z : {z // z ∉ F₀}, f z := by
    rw [hatomic, ← hsplit]
    abel
  rw [show (∑ z ∈ F₀, μ.real {(z : Circle)} •
      ((z : Circle) : ℂ) ^ n) = ∑ z ∈ F₀, f z by rfl, hdiff]
  calc
    ‖∑' z : {z // z ∉ F₀}, f z‖ ≤
        ∑' z : {z // z ∉ F₀}, ‖f z‖ := by
      apply norm_tsum_le_tsum_norm
      exact hf.norm.subtype _
    _ = ∑' z : {z // z ∉ F₀}, w z := by
      apply tsum_congr
      intro z
      simp [f, w, Real.norm_eq_abs,
        abs_of_nonneg measureReal_nonneg]
    _ < ε := hF₀ F₀ le_rfl

end

end Erdos254.SpectralWienerDecomposition


/-! ## AtomicBohrLower.lean -/

namespace Erdos254.AtomicBohrLower

open MeasureTheory
open scoped BigOperators Topology
open Erdos254.AtomicDecomposition Erdos254.SpectralWienerDecomposition

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- A positive atom at the trivial character gives a finite-dimensional Bohr
neighborhood on which the full atomic Fourier series stays uniformly positive. -/
theorem exists_finite_circle_bohr_atomic_lower
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (δ : ℝ) (hδ : 0 < δ) (hδatom : δ ≤ μ.real {(1 : Circle)}) :
    ∃ d : ℕ, ∃ a : Fin d → Circle, ∃ U : Set (Fin d → Circle),
      IsOpen U ∧ (fun _ => (1 : Circle)) ∈ U ∧
      ∀ n : ℕ, (fun i => a i ^ n) ∈ U → δ / 2 < (atomicCoeff μ n).re := by
  obtain ⟨F, hF⟩ := exists_finite_atomic_approximation μ (δ / 8) (by positivity)
  let e : Fin F.card ≃ {z : atomSet μ // z ∈ F} := F.equivFin.symm
  let a : Fin F.card → Circle := fun i => ((e i : atomSet μ) : Circle)
  let mass : ℝ := ∑ z ∈ F, μ.real {(z : Circle)}
  let g : (Fin F.card → Circle) → ℝ := fun x =>
    (∑ i : Fin F.card,
      ((μ.real {((e i : atomSet μ) : Circle)} : ℝ) : ℂ) * (x i : ℂ)).re
  let U : Set (Fin F.card → Circle) := {x | mass - δ / 8 < g x}
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hUopen : IsOpen U := hg.isOpen_preimage _ isOpen_Ioi
  have hsum_e (q : atomSet μ → ℂ) :
      (∑ i : Fin F.card, q (e i)) = ∑ z ∈ F, q z := by
    calc
      (∑ i : Fin F.card, q (e i)) =
          ∑ z : {z : atomSet μ // z ∈ F}, q z :=
        e.sum_comp (fun z : {z : atomSet μ // z ∈ F} => q z)
      _ = ∑ z ∈ F, q z := Finset.sum_coe_sort F q
  have hg_one : g (fun _ => (1 : Circle)) = mass := by
    dsimp [g, mass]
    simp only [mul_one]
    have hs := hsum_e (fun z : atomSet μ =>
      ((μ.real {(z : Circle)} : ℝ) : ℂ))
    rw [hs]
    simp
  have hone : (fun _ => (1 : Circle)) ∈ U := by
    dsimp [U]
    rw [hg_one]
    linarith [hδ]
  refine ⟨F.card, a, U, hUopen, hone, ?_⟩
  intro n hnU
  have hfinite : g (fun i => a i ^ n) =
      (∑ z ∈ F, μ.real {(z : Circle)} • (((z : atomSet μ) : Circle) : ℂ) ^ n).re := by
    dsimp only [g]
    have hpow (i : Fin F.card) :
        ((a i ^ n : Circle) : ℂ) =
          ((((e i : {z : atomSet μ // z ∈ F}) : atomSet μ) : Circle) : ℂ) ^ n := by
      rw [Circle.coe_pow]
    simp_rw [hpow]
    have hs := hsum_e (fun z : atomSet μ =>
      ((μ.real {(z : Circle)} : ℝ) : ℂ) * (((z : Circle) : ℂ) ^ n))
    rw [hs]
    simp_rw [Complex.real_smul]
  have hclose_n := hF n
  have hclose_zero := hF 0
  have hatom0 : δ ≤ (atomicCoeff μ 0).re :=
    hδatom.trans (singleton_one_mass_le_atomicCoeff_zero μ)
  have hmass : δ - δ / 8 < mass := by
    have hre : |(atomicCoeff μ 0).re - mass| < δ / 8 := by
      have := Complex.abs_re_le_norm
        (atomicCoeff μ 0 - ∑ z ∈ F,
          μ.real {(z : Circle)} • (((z : atomSet μ) : Circle) : ℂ) ^ 0)
      have hsimp :
          (∑ z ∈ F, μ.real {(z : Circle)} •
            (((z : atomSet μ) : Circle) : ℂ) ^ 0).re = mass := by
        dsimp [mass]
        simp
      change |(atomicCoeff μ 0).re -
        (∑ z ∈ F, μ.real {(z : Circle)} •
          (((z : atomSet μ) : Circle) : ℂ) ^ 0).re| ≤ _ at this
      rw [hsimp] at this
      exact this.trans_lt hclose_zero
    nlinarith [hatom0, (abs_lt.mp hre).2]
  have hgLower : mass - δ / 8 < g (fun i => a i ^ n) := hnU
  rw [hfinite] at hgLower
  have hre_n : |(atomicCoeff μ n).re -
      (∑ z ∈ F, μ.real {(z : Circle)} •
        (((z : atomSet μ) : Circle) : ℂ) ^ n).re| < δ / 8 := by
    have hrele := Complex.abs_re_le_norm
      (atomicCoeff μ n - ∑ z ∈ F,
        μ.real {(z : Circle)} • (((z : atomSet μ) : Circle) : ℂ) ^ n)
    change |(atomicCoeff μ n).re -
      (∑ z ∈ F, μ.real {(z : Circle)} •
        (((z : atomSet μ) : Circle) : ℂ) ^ n).re| ≤ _ at hrele
    exact hrele.trans_lt hclose_n
  have hlowerRe := (abs_lt.mp hre_n).1
  linarith

end

end Erdos254.AtomicBohrLower


/-! ## CesaroErrorThick.lean -/

namespace Erdos254.CesaroErrorThick

open Filter Topology
open scoped BigOperators
open Erdos254.PiecewiseAssembly

noncomputable section

attribute [local instance] Classical.propDecidable

lemma card_hits_of_no_empty_block
    (E : Set ℕ) (N L : ℕ)
    (hblock : ∀ a : ℕ, a + L < N → ∃ k : ℕ, k ≤ L ∧ a + k ∈ E) :
    N / (L + 1) ≤ ((Finset.range N).filter (fun n => n ∈ E)).card := by
  classical
  let Q := N / (L + 1)
  have hex : ∀ j : Fin Q, ∃ k : ℕ, k ≤ L ∧ j.val * (L + 1) + k ∈ E := by
    intro j
    apply hblock
    have hj : (j.val + 1) * (L + 1) ≤ N := by
      apply (Nat.le_div_iff_mul_le (by omega)).mp
      exact j.isLt
    calc
      j.val * (L + 1) + L < j.val * (L + 1) + (L + 1) := by omega
      _ = (j.val + 1) * (L + 1) := by ring
      _ ≤ N := hj
  choose k hkL hkE using hex
  let f : Fin Q → ℕ := fun j => j.val * (L + 1) + k j
  have hfinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hijlt | hjilt
    · have hiupper : f i < (i.val + 1) * (L + 1) := by
        dsimp [f]
        calc
          i.val * (L + 1) + k i ≤ i.val * (L + 1) + L :=
            Nat.add_le_add_left (hkL i) _
          _ < i.val * (L + 1) + (L + 1) := by omega
          _ = (i.val + 1) * (L + 1) := by ring
      have hjlower : j.val * (L + 1) ≤ f j := by
        dsimp [f]
        exact Nat.le_add_right _ _
      have hblocks : (i.val + 1) * (L + 1) ≤ j.val * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      exact (not_lt_of_ge hjlower) (hij ▸ hiupper.trans_le hblocks)
    · have hjupper : f j < (j.val + 1) * (L + 1) := by
        dsimp [f]
        calc
          j.val * (L + 1) + k j ≤ j.val * (L + 1) + L :=
            Nat.add_le_add_left (hkL j) _
          _ < j.val * (L + 1) + (L + 1) := by omega
          _ = (j.val + 1) * (L + 1) := by ring
      have hilower : i.val * (L + 1) ≤ f i := by
        dsimp [f]
        exact Nat.le_add_right _ _
      have hblocks : (j.val + 1) * (L + 1) ≤ i.val * (L + 1) :=
        Nat.mul_le_mul_right (L + 1) (by omega)
      exact (not_lt_of_ge hilower) (hij.symm ▸ hjupper.trans_le hblocks)
  have hfmem : ∀ j, f j ∈ (Finset.range N).filter (fun n => n ∈ E) := by
    intro j
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, hkE j⟩
    have hj : (j.val + 1) * (L + 1) ≤ N := by
      apply (Nat.le_div_iff_mul_le (by omega)).mp
      exact j.isLt
    dsimp [f]
    calc
      j.val * (L + 1) + k j ≤ j.val * (L + 1) + L :=
        Nat.add_le_add_left (hkL j) _
      _ < j.val * (L + 1) + (L + 1) := by omega
      _ = (j.val + 1) * (L + 1) := by ring
      _ ≤ N := hj
  let emb : Fin Q ↪ {n // n ∈ (Finset.range N).filter (fun n => n ∈ E)} :=
    ⟨fun j => ⟨f j, hfmem j⟩, fun i j h => hfinj (congrArg Subtype.val h)⟩
  simpa [Q] using Fintype.card_le_of_injective emb emb.injective

/-- A sequence whose squared Cesàro means tend to zero is below every fixed
positive threshold on arbitrarily long consecutive intervals. -/
theorem small_error_set_is_thick
    (r : ℕ → ℝ)
    (hr : Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (r n) ^ 2)
      atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    IsThick {n | |r n| < η} := by
  intro L
  let Q : ℕ := L + 1
  have hsmall' := (tendsto_order.1 hr).2 (η ^ 2 / (4 * Q)) (by
    dsimp [Q]
    positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsmall'
  let N := max N₀ (2 * Q)
  have hNavg : (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (r n) ^ 2 <
      η ^ 2 / (4 * Q) := hN₀ N (le_max_left _ _)
  let E : Set ℕ := {n | η ≤ |r n|}
  by_contra hnot
  have hblock : ∀ a : ℕ, a + L < N → ∃ k : ℕ, k ≤ L ∧ a + k ∈ E := by
    intro a ha
    by_contra hempty
    apply hnot
    refine ⟨a, ?_⟩
    intro k hk
    have : ¬η ≤ |r (a + k)| := by
      intro hkE
      exact hempty ⟨k, hk, hkE⟩
    exact lt_of_not_ge this
  let EN := (Finset.range N).filter (fun n => n ∈ E)
  have hcardLower : N / (L + 1) ≤ EN.card := by
    dsimp only [EN]
    exact card_hits_of_no_empty_block E N L hblock
  have hsumLower : (EN.card : ℝ) * η ^ 2 ≤
      ∑ n ∈ Finset.range N, (r n) ^ 2 := by
    calc
      (EN.card : ℝ) * η ^ 2 = ∑ _n ∈ EN, η ^ 2 := by simp [EN]
      _ ≤ ∑ n ∈ EN, (r n) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hnE := (Finset.mem_filter.mp hn).2
        dsimp [E] at hnE
        calc
          η ^ 2 ≤ |r n| ^ 2 := (sq_le_sq₀ hη.le (abs_nonneg _)).2 hnE
          _ = (r n) ^ 2 := sq_abs _
      _ ≤ ∑ n ∈ Finset.range N, (r n) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n hn hn'
        positivity
  have hNpos : 0 < N := by dsimp [N, Q]; omega
  have hcardReal : (N : ℝ) / (2 * Q) ≤ EN.card := by
    have hdiv : N / Q ≤ EN.card := by
      simpa [Q, EN] using hcardLower
    have hfloor : (N : ℝ) / (2 * Q) ≤ (N / Q : ℕ) := by
      have hQpos : 0 < Q := by dsimp [Q]; omega
      have hNQ : 2 * Q ≤ N := le_max_right _ _
      have hq2 : 2 ≤ N / Q := (Nat.le_div_iff_mul_le hQpos).2 hNQ
      have hrem : N < (N / Q + 1) * Q := by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hQpos
      rw [div_le_iff₀]
      · exact_mod_cast (show N ≤ (N / Q) * (2 * Q) by nlinarith)
      · positivity
    exact hfloor.trans (by exact_mod_cast hdiv)
  have hQreal : (0 : ℝ) < Q := by
    dsimp [Q]
    positivity
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hηsq : 0 ≤ η ^ 2 := sq_nonneg η
  have hfirst : η ^ 2 / (2 * Q) =
      (((N : ℝ) / (2 * Q)) * η ^ 2) / N := by
    field_simp
  have hmiddle : (((N : ℝ) / (2 * Q)) * η ^ 2) / N ≤
      ((EN.card : ℝ) * η ^ 2) / N := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcardReal hηsq) hNreal.le
  have hlast : ((EN.card : ℝ) * η ^ 2) / N ≤
      (∑ n ∈ Finset.range N, (r n) ^ 2) / N :=
    div_le_div_of_nonneg_right hsumLower hNreal.le
  have havgLower : η ^ 2 / (2 * Q) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (r n) ^ 2 := by
    rw [inv_mul_eq_div]
    exact hfirst ▸ hmiddle.trans hlast
  have hsep : η ^ 2 / (4 * Q) < η ^ 2 / (2 * Q) := by
    exact div_lt_div_of_pos_left (sq_pos_of_pos hη) (by positivity)
      (by nlinarith [hQreal])
  exact (not_lt_of_ge havgLower) (hNavg.trans hsep)

/-- A Bohr-structured lower bound survives a squared-Cesàro-null error on a
thick set. This is the elementary final step in Følner's almost-Bohr theorem. -/
theorem bohr_lower_bound_survives_cesaro_error
    {d : ℕ} (a : UnitAddTorus (Fin d)) (U : Set (UnitAddTorus (Fin d)))
    (h r φ : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hh : ∀ n : ℕ, n • a ∈ U → η ≤ h n)
    (hdecomp : ∀ n : ℕ, φ n = h n + r n)
    (hr : Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (r n) ^ 2)
      atTop (𝓝 0))
    (S : Set ℕ) (hpositive : ∀ n : ℕ, 0 < φ n → n ∈ S) :
    ∃ J : Set ℕ, IsThick J ∧
      ∀ n : ℕ, n • a ∈ U → n ∈ J → n ∈ S := by
  let J : Set ℕ := {n | |r n| < η}
  refine ⟨J, small_error_set_is_thick r hr η hη, ?_⟩
  intro n hnU hnJ
  apply hpositive n
  have hhn := hh n hnU
  have hrn : |r n| < η := hnJ
  rw [hdecomp]
  have hrbelow : -η < r n := neg_lt_of_abs_lt hrn
  linarith

end

end Erdos254.CesaroErrorThick


/-! ## SpectralAlmostBohr.lean -/

namespace Erdos254.SpectralAlmostBohr

open MeasureTheory
open scoped BigOperators Topology
open Erdos254.AtomicDecomposition Erdos254.SpectralWienerDecomposition
open Erdos254.AtomicBohrLower Erdos254.CesaroErrorThick
open Erdos254.PiecewiseAssembly

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- Spectral Følner principle: if a finite circle measure has positive mass at
the trivial character, then the positivity set of its Fourier coefficients
contains a finite-dimensional Bohr neighborhood intersected with a thick set. -/
theorem spectral_positive_set_contains_piecewise_bohr
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (δ : ℝ) (hδ : 0 < δ) (hδatom : δ ≤ μ.real {(1 : Circle)})
    (S : Set ℕ)
    (hpositive : ∀ n : ℕ, 0 < (∫ z : Circle, (z : ℂ) ^ n ∂μ).re → n ∈ S) :
    ∃ d : ℕ, ∃ a : Fin d → Circle, ∃ U : Set (Fin d → Circle),
      IsOpen U ∧ (fun _ => (1 : Circle)) ∈ U ∧
      ∃ J : Set ℕ, IsThick J ∧
        ∀ n : ℕ, (fun i => a i ^ n) ∈ U → n ∈ J → n ∈ S := by
  obtain ⟨d, a, U, hUopen, hone, hatomic⟩ :=
    exists_finite_circle_bohr_atomic_lower μ δ hδ hδatom
  let r : ℕ → ℝ := fun n => (continuousCoeff μ n).re
  let J : Set ℕ := {n | |r n| < δ / 2}
  have hr : Filter.Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (r n) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa [r] using tendsto_cesaro_sq_re_continuousCoeff μ
  have hJ : IsThick J := by
    apply small_error_set_is_thick r hr (δ / 2)
    positivity
  refine ⟨d, a, U, hUopen, hone, J, hJ, ?_⟩
  intro n hnU hnJ
  apply hpositive n
  have ha := hatomic n hnU
  have hrsmall : |r n| < δ / 2 := hnJ
  have hrbelow : -(δ / 2) < r n := neg_lt_of_abs_lt hrsmall
  have hcoeff := coeff_eq_atomic_add_continuous μ n
  have hre := congrArg Complex.re hcoeff
  change (∫ z : Circle, (z : ℂ) ^ n ∂μ).re =
      (atomicCoeff μ n).re + r n at hre
  rw [hre]
  nlinarith

end

end Erdos254.SpectralAlmostBohr


/-! ## CirclePiecewiseToAddCircle.lean -/

namespace Erdos254.CirclePiecewiseToAddCircle

open scoped Topology
open Erdos254.PiecewiseAssembly

noncomputable section

private lemma toCircle_arg_div_two_pi (z : Circle) :
    AddCircle.toCircle ((((z : ℂ).arg / (2 * Real.pi) : ℝ) : UnitAddCircle)) = z := by
  rw [AddCircle.toCircle_apply_mk]
  rw [show 2 * Real.pi / (1 : ℝ) * ((z : ℂ).arg / (2 * Real.pi)) =
      (z : ℂ).arg by field_simp [Real.pi_ne_zero]]
  exact Circle.exp_arg z

/-- Translate a multiplicative finite-circle piecewise-Bohr witness into the
additive unit-torus coordinates used by the BFW interface. -/
theorem circle_piecewise_bohr_to_additive
    {d : ℕ} (a : Fin d → Circle) (U : Set (Fin d → Circle))
    (hU : IsOpen U) (hone : (fun _ => (1 : Circle)) ∈ U)
    (J S : Set ℕ) (hJ : IsThick J)
    (hinc : ∀ n : ℕ, (fun i => a i ^ n) ∈ U → n ∈ J → n ∈ S) :
    ∃ α : Fin d → ℝ, ∃ V : Set (UnitAddTorus (Fin d)),
      IsOpen V ∧ (0 : ℕ) • (fun i => (α i : UnitAddCircle)) ∈ V ∧
      IsThick J ∧
      ∀ n : ℕ, n • (fun i => (α i : UnitAddCircle)) ∈ V → n ∈ J → n ∈ S := by
  let α : Fin d → ℝ := fun i => (a i : ℂ).arg / (2 * Real.pi)
  let T : UnitAddTorus (Fin d) → (Fin d → Circle) := fun x i =>
    AddCircle.toCircle (x i)
  let V : Set (UnitAddTorus (Fin d)) := T ⁻¹' U
  have hT : Continuous T := by
    dsimp [T]
    fun_prop
  have hV : IsOpen V := hU.preimage hT
  have hzero : (0 : UnitAddTorus (Fin d)) ∈ V := by
    dsimp [V, T]
    simpa using hone
  refine ⟨α, V, hV, ?_, hJ, ?_⟩
  · simpa using hzero
  · intro n hnV hnJ
    apply hinc n _ hnJ
    have hmap : T (n • (fun i => (α i : UnitAddCircle))) =
        (fun i => a i ^ n) := by
      funext i
      dsimp [T]
      rw [AddCircle.toCircle_nsmul, toCircle_arg_div_two_pi]
    exact hmap ▸ hnV

end

end Erdos254.CirclePiecewiseToAddCircle


/-! ## BohrReturnSyndetic.lean -/

namespace Erdos254.BohrReturnSyndetic

open Set Filter Topology
open scoped BigOperators

noncomputable section

/-- Return times of a rotation to an open identity neighborhood in a compact
additive group have uniformly bounded forward gaps. -/
theorem compact_rotation_return_syndetic
    {T : Type*} [TopologicalSpace T] [T2Space T] [AddCommGroup T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (a : T) (V : Set T) (hVopen : IsOpen V) (hzero : (0 : T) ∈ V) :
    ∃ K : ℕ, ∀ t : ℕ, ∃ q : ℕ, q ≤ K ∧ (t + q) • a ∈ V := by
  let H : Set T := closure (Set.range fun n : ℕ => n • a)
  let O : ℕ → Set T := fun n => {x | x + n • a ∈ V}
  have hOopen : ∀ n : ℕ, IsOpen (O n) := by
    intro n
    exact hVopen.preimage (continuous_id.add continuous_const)
  have hneg {x : T} (hx : x ∈ H) : -x ∈ H := by
    have hxz : x ∈ closure (Set.range fun z : ℤ => z • a) := by
      rw [closure_range_zsmul_eq_nsmul]
      exact hx
    have hxsub : x ∈ (AddSubgroup.zmultiples a).topologicalClosure := by
      change x ∈ ((AddSubgroup.zmultiples a).topologicalClosure : Set T)
      rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]
      exact hxz
    have hnegsub := (AddSubgroup.zmultiples a).topologicalClosure.neg_mem hxsub
    have hnegz : -x ∈ closure (Set.range fun z : ℤ => z • a) := by
      change -x ∈ ((AddSubgroup.zmultiples a).topologicalClosure : Set T) at hnegsub
      rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples] at hnegsub
      exact hnegsub
    rw [closure_range_zsmul_eq_nsmul] at hnegz
    exact hnegz
  have hcover : H ⊆ ⋃ n : ℕ, O n := by
    intro x hx
    let W : Set T := {y | x + y ∈ V}
    have hWopen : IsOpen W := hVopen.preimage (continuous_const.add continuous_id)
    have hnegW : -x ∈ W := by
      dsimp [W]
      simpa using hzero
    have hmeet := (mem_closure_iff.mp (hneg hx)) W hWopen hnegW
    obtain ⟨y, hyW, n, rfl⟩ := hmeet
    apply mem_iUnion.mpr
    exact ⟨n, hyW⟩
  have hHcompact : IsCompact H := isClosed_closure.isCompact
  obtain ⟨s, hscover⟩ := hHcompact.elim_finite_subcover O hOopen hcover
  let K : ℕ := ∑ n ∈ s, n
  refine ⟨K, ?_⟩
  intro t
  have htH : t • a ∈ H := subset_closure ⟨t, rfl⟩
  have htcover := hscover htH
  simp only [mem_iUnion] at htcover
  obtain ⟨q, hq⟩ := htcover
  obtain ⟨hqS, hqO⟩ := hq
  refine ⟨q, ?_, ?_⟩
  · dsimp [K]
    exact Finset.single_le_sum (s := s) (f := fun n : ℕ => n)
      (fun _ _ => Nat.zero_le _) hqS
  · change t • a + q • a ∈ V at hqO
    simpa [add_nsmul] using hqO

end

end Erdos254.BohrReturnSyndetic


/-! ## PiecewiseFiniteEmbedding.lean -/

namespace Erdos254.PiecewiseFiniteEmbedding

open Filter Topology
open scoped BigOperators
open Erdos254.PiecewiseAssembly Erdos254.BohrReturnSyndetic

noncomputable section

/-- A piecewise-Bohr return set finitely contains a smaller pure Bohr return
set. Thickness supplies a long interval, while syndeticity of the smaller
return set lets the common translating shift be chosen inside that interval. -/
theorem pure_bohr_finitely_embeds_piecewise
    {T : Type*} [TopologicalSpace T] [T2Space T] [AddCommGroup T]
    [IsTopologicalAddGroup T] [CompactSpace T]
    (a : T) (U : Set T) (hUopen : IsOpen U) (hzero : (0 : T) ∈ U)
    (J Q : Set ℕ) (hJ : IsThick J)
    (hQ : ∀ n : ℕ, n • a ∈ U → n ∈ J → n ∈ Q) :
    ∃ V : Set T, IsOpen V ∧ (0 : T) ∈ V ∧
      ∀ F : Finset ℕ, (∀ n ∈ F, n • a ∈ V) →
        ∃ r : ℕ, ∀ n ∈ F, n + r ∈ Q := by
  obtain ⟨V, hVopen, hVzero, hVV⟩ :=
    exists_open_nhds_zero_half (hUopen.mem_nhds hzero)
  obtain ⟨K, hK⟩ := compact_rotation_return_syndetic a V hVopen hVzero
  refine ⟨V, hVopen, hVzero, ?_⟩
  intro F hF
  let R : ℕ := ∑ n ∈ F, n
  obtain ⟨t, ht⟩ := hJ (K + R)
  obtain ⟨q, hqK, hqphase⟩ := hK t
  refine ⟨t + q, ?_⟩
  intro n hnF
  apply hQ (n + (t + q))
  · have hnphase := hF n hnF
    have hadd := hVV _ hnphase _ hqphase
    simpa [add_nsmul, add_assoc, add_comm, add_left_comm] using hadd
  · have hnR : n ≤ R := by
      dsimp [R]
      exact Finset.single_le_sum (s := F) (f := fun m : ℕ => m)
        (fun _ _ => Nat.zero_le _) hnF
    have hqn : q + n ≤ K + R := Nat.add_le_add hqK hnR
    have := ht (q + n) hqn
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

end

end Erdos254.PiecewiseFiniteEmbedding


/-! ## BFWFromSpectral.lean -/

namespace Erdos254.BFWFromSpectral

open MeasureTheory
open scoped Topology
open Erdos254.PiecewiseAssembly Erdos254.GeneralBFWReduction
open Erdos254.FiniteEmbeddingPiecewiseBohrOrbit
open Erdos254.SyndeticCrossSpectralEmbedding Erdos254.SpectralAlmostBohr
open Erdos254.CirclePiecewiseToAddCircle Erdos254.PiecewiseFiniteEmbedding

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- The Bergelson--Furstenberg--Weiss piecewise-Bohr sumset theorem, proved by
finite cyclic cross-correlation, compact spectral limits, Wiener's lemma, and
finite-embedding reassembly. -/
theorem general_bfw_from_spectral : SyndeticSumsetPiecewiseBohr := by
  intro S₀ S₁ hsynd
  have h₀ : ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ S₀ ∧ s ≤ n ∧ n ≤ s + K := by
    simpa using hsynd (0 : Fin 2)
  have h₁ : ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ S₁ ∧ s ≤ n ∧ n ≤ s + K := by
    simpa using hsynd (1 : Fin 2)
  let S : Set ℕ := {z | ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = z}
  obtain ⟨μ, hμatom, hembedE⟩ :=
    exists_cross_spectral_finite_embedding S₀ S₁ h₀ h₁
  let E : Set ℕ :=
    {n | 0 < (∫ z : Circle, (z : ℂ) ^ n ∂(μ : Measure Circle)).re}
  obtain ⟨d, a, U, hUopen, hone, J, hJ, hpieceE⟩ :=
    spectral_positive_set_contains_piecewise_bohr μ
      ((μ : Measure Circle).real {(1 : Circle)}) hμatom le_rfl E
      (fun n hn => hn)
  obtain ⟨α, V, hVopen, hzeroV, _, hpieceE'⟩ :=
    circle_piecewise_bohr_to_additive a U hUopen hone J E hJ hpieceE
  let avec : UnitAddTorus (Fin d) := fun i => (α i : UnitAddCircle)
  have hzeroV' : (0 : UnitAddTorus (Fin d)) ∈ V := by
    simpa [avec] using hzeroV
  obtain ⟨W, hWopen, hzeroW, hWE⟩ :=
    pure_bohr_finitely_embeds_piecewise avec V hVopen hzeroV' J E hJ
      (fun n hnV hnJ => hpieceE' n hnV hnJ)
  have hWS : ∀ F : Finset ℕ,
      (∀ n ∈ F, n • avec ∈ W) →
      ∃ r : ℕ, ∀ n ∈ F, n + r ∈ S := by
    intro F hF
    obtain ⟨r₁, hr₁⟩ := hWE F hF
    let G : Finset ℕ := F.image (fun n => n + r₁)
    have hGE : ∀ n ∈ G, n ∈ E := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      exact hr₁ m hm
    obtain ⟨r₂, hr₂⟩ := hembedE G hGE
    refine ⟨r₁ + r₂, ?_⟩
    intro n hn
    have hnG : n + r₁ ∈ G := Finset.mem_image.mpr ⟨n, hn, rfl⟩
    have hthis := hr₂ (n + r₁) hnG
    change ∃ s₀ ∈ S₀, ∃ s₁ ∈ S₁, s₀ + s₁ = n + (r₁ + r₂)
    simpa [Nat.add_assoc] using hthis
  obtain ⟨W', hW'open, n₀, hn₀W', J', hJ', hfinal⟩ :=
    piecewise_bohr_of_finite_embedding_orbit avec W hWopen 0
      (by simpa using hzeroW) S hWS
  refine ⟨d, α, W', hW'open, n₀, hn₀W', J', hJ', ?_⟩
  intro n hnJ hnW
  exact hfinal n hnJ hnW

end

end Erdos254.BFWFromSpectral


/-! ## CompactCorrectionCover.lean -/

namespace Erdos254.CompactCorrectionCover

open scoped BigOperators Topology
open Erdos254.PiecewiseAssembly

noncomputable section

variable {T : Type*} [TopologicalSpace T] [AddCommGroup T]
  [IsTopologicalAddGroup T] [CompactSpace T]

/-- Density of representable correction phases in a closed orbit subgroup
produces one finite correction family covering every orbit point by a fixed
open target. -/
theorem finite_correction_cover
    (C : Set ℕ) (a : T) (H : AddSubgroup T) (hHclosed : IsClosed (H : Set T))
    (haH : a ∈ H)
    (hcorr : ∀ x ∈ H, ∀ O : Set T, IsOpen O → x ∈ O →
      ∃ q : ℕ, Representable C q ∧ q • a ∈ O)
    (U : Set T) (hUopen : IsOpen U)
    (n₀ : ℕ) (hn₀U : n₀ • a ∈ U) :
    ∃ Q : Finset ℕ, ∃ N₀ : ℕ,
      (∀ q ∈ Q, Representable C q) ∧
      (∀ n : ℕ, N₀ ≤ n →
        ∃ q ∈ Q, q ≤ n ∧ (n - q) • a ∈ U) := by
  let I := {q : ℕ // Representable C q}
  let V : I → Set T := fun q => {x | x - q.1 • a ∈ U}
  have hVopen : ∀ q, IsOpen (V q) := by
    intro q
    exact hUopen.preimage (continuous_id.sub continuous_const)
  have hcover : (H : Set T) ⊆ ⋃ q : I, V q := by
    intro x hxH
    have hyH : x - n₀ • a ∈ H := H.sub_mem hxH (H.nsmul_mem haH n₀)
    let O : Set T := {y | x - y ∈ U}
    have hOopen : IsOpen O := hUopen.preimage (continuous_const.sub continuous_id)
    have hyO : x - n₀ • a ∈ O := by
      change x - (x - n₀ • a) ∈ U
      simpa only [sub_sub_cancel] using hn₀U
    obtain ⟨q, hqC, hqO⟩ := hcorr (x - n₀ • a) hyH O hOopen hyO
    exact Set.mem_iUnion.mpr ⟨⟨q, hqC⟩, hqO⟩
  obtain ⟨F, hFcover⟩ := hHclosed.isCompact.elim_finite_subcover
    V hVopen hcover
  let Q : Finset ℕ := F.map ⟨Subtype.val, Subtype.val_injective⟩
  let N₀ : ℕ := ∑ q ∈ Q, q
  refine ⟨Q, N₀, ?_, ?_⟩
  · intro q hqQ
    change q ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩ at hqQ
    rw [Finset.mem_map] at hqQ
    obtain ⟨r, hrF, rfl⟩ := hqQ
    exact r.2
  · intro n hn
    have hnH : n • a ∈ H := H.nsmul_mem haH n
    obtain ⟨r, hrF, hnr⟩ := Set.mem_iUnion₂.mp (hFcover hnH)
    have hrQ : r.1 ∈ Q := by
      change r.1 ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩
      exact Finset.mem_map.mpr ⟨r, hrF, rfl⟩
    have hrN : r.1 ≤ N₀ := by
      calc
        r.1 = ∑ q ∈ ({r.1} : Finset ℕ), q := by simp
        _ ≤ ∑ q ∈ Q, q := Finset.sum_le_sum_of_subset (by simpa using hrQ)
    have hrn : r.1 ≤ n := hrN.trans hn
    refine ⟨r.1, hrQ, hrn, ?_⟩
    have hphase : (n - r.1) • a = n • a - r.1 • a := by
      apply eq_sub_iff_add_eq.mpr
      rw [← add_nsmul]
      congr 1
      exact Nat.sub_add_cancel hrn
    rw [hphase]
    exact hnr

end

end Erdos254.CompactCorrectionCover


/-! ## ConditionalBohrCriterion.lean -/

namespace Erdos254.ConditionalBohrCriterion

open scoped Topology
open Erdos254.PiecewiseAssembly Erdos254.CompactCorrectionCover

noncomputable section

variable {T : Type*} [TopologicalSpace T] [AddCommGroup T]
  [IsTopologicalAddGroup T] [CompactSpace T]

/-- Formal compact-group core of the Bergelson--Simmons completeness
criterion. All use of summands is explicitly disjoint. -/
theorem conditional_piecewise_bohr_completeness
    (B C D : Set ℕ)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (a : T) (H : AddSubgroup T) (hHclosed : IsClosed (H : Set T))
    (haH : a ∈ H)
    (hcorr : ∀ x ∈ H, ∀ O : Set T, IsOpen O → x ∈ O →
      ∃ q : ℕ, Representable C q ∧ q • a ∈ O)
    (U : Set T) (hUopen : IsOpen U)
    (n₀ : ℕ) (hn₀U : n₀ • a ∈ U)
    (J : Set ℕ) (hJ : IsThick J)
    (hpiece : ∀ n : ℕ, n ∈ J → n • a ∈ U → Representable B n)
    (K : ℕ) (hsyndetic : ∀ n : ℕ, ∃ s : ℕ,
      Representable D s ∧ s ≤ n ∧ n ≤ s + K) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Representable (B ∪ C ∪ D) n := by
  obtain ⟨Q, N₁, hQ, hcover⟩ := finite_correction_cover C a H hHclosed haH
    hcorr U hUopen n₀ hn₀U
  exact piecewise_correction_syndetic_assembly B C D hBC hBD hCD J
    (fun n => n • a ∈ U) hJ hpiece Q hQ N₁ hcover K hsyndetic

end

end Erdos254.ConditionalBohrCriterion


/-! ## Statement.lean -/

/-!
# Erdős Problem 254: canonical formal statement

We use the definitions below. No theorem in this project assumes Statement.
-/

namespace Erdos254

open Filter
open scoped BigOperators

noncomputable section

/-- Distance from a real number to the nearest integer.  Since
`Int.fract x ∈ [0,1)`, the two candidates are the floor and the next integer. -/
def nearestIntegerDistance (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- Number of members of `A` in the integer interval `[1,x]`. -/
def countingFunction (A : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (fun n => n ∈ A)).card

/-- The cardinality difference in the first hypothesis. -/
def dyadicIncrement (A : Set ℕ) (x : ℕ) : ℕ :=
  countingFunction A (2 * x) - countingFunction A x

/-- Partial sums, in the natural order, of the nonnegative series appearing in
Problem 254. -/
def phasePartialSum (A : Set ℕ) (θ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ A),
    nearestIntegerDistance (θ * (n : ℝ))

/-- Every sufficiently large natural number is a sum of distinct members of
`A`; distinctness is encoded by the use of a `Finset`. -/
def IsComplete (A : Set ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m →
    ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ ∑ n ∈ s, n = m

/-- Faithful formalization of Erdős Problem 254. -/
def Statement : Prop :=
  ∀ A : Set ℕ,
    Tendsto (dyadicIncrement A) (atTop : Filter ℕ) atTop →
    (∀ θ : ℝ, θ ∈ Set.Ioo 0 1 →
      Tendsto (phasePartialSum A θ) atTop atTop) →
    IsComplete A

end

end Erdos254


/-! ## PhaseEscape.lean -/

namespace Erdos254.PhaseEscape

open scoped BigOperators

/-- A representative of a real number modulo one in `[-1/2,1/2]`. -/
noncomputable def centeredFraction (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1

lemma centeredFraction_nonneg_iff (x : ℝ) :
    0 ≤ centeredFraction x ↔ Int.fract x ≤ 1 / 2 := by
  rw [centeredFraction]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => Int.fract_nonneg x⟩
  · constructor
    · intro hx
      have hlt := Int.fract_lt_one x
      linarith
    · exact fun hx => (h hx).elim

lemma abs_centeredFraction (x : ℝ) :
    |centeredFraction x| = nearestIntegerDistance x := by
  rw [centeredFraction, nearestIntegerDistance]
  split_ifs with h
  · rw [abs_of_nonneg (Int.fract_nonneg x), min_eq_left (by linarith)]
  · have hhalf : 1 / 2 < Int.fract x := lt_of_not_ge h
    have hnonpos : Int.fract x - 1 ≤ 0 := (Int.fract_lt_one x).le |> sub_nonpos.mpr
    rw [abs_of_nonpos hnonpos, min_eq_right (by linarith)]
    ring

lemma centeredFraction_le_half (x : ℝ) : centeredFraction x ≤ 1 / 2 := by
  rw [centeredFraction]
  split_ifs with h
  · exact h
  · have := Int.fract_lt_one x
    linarith

lemma neg_centeredFraction_le_half (x : ℝ) : -centeredFraction x ≤ 1 / 2 := by
  rw [centeredFraction]
  split_ifs with h
  · have := Int.fract_nonneg x
    linarith
  · have hhalf : 1 / 2 < Int.fract x := lt_of_not_ge h
    linarith

/-- If bounded nonnegative weights have total at least `1/4`, some subfamily
has total between `1/4` and `3/4`. -/
lemma exists_subset_sum_quarter {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ)
    (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw : ∀ a ∈ s, w a ≤ 1 / 2)
    (hs : 1 / 4 ≤ ∑ a ∈ s, w a) :
    ∃ t : Finset α, t ⊆ s ∧
      1 / 4 ≤ ∑ a ∈ t, w a ∧ ∑ a ∈ t, w a ≤ 3 / 4 := by
  classical
  induction s using Finset.induction with
  | empty =>
      exfalso
      norm_num at hs
  | @insert a s ha ih =>
      by_cases hrest : 1 / 4 ≤ ∑ x ∈ s, w x
      · obtain ⟨t, hts, hlo, hhi⟩ := ih
          (fun x hx => hw0 x (Finset.mem_insert_of_mem hx))
          (fun x hx => hw x (Finset.mem_insert_of_mem hx)) hrest
        exact ⟨t, hts.trans (Finset.subset_insert a s), hlo, hhi⟩
      · refine ⟨insert a s, Finset.Subset.rfl, ?_, ?_⟩
        · exact hs
        · rw [Finset.sum_insert ha]
          have ha' := hw a (Finset.mem_insert_self a s)
          linarith

/-- A finite family with total nearest-integer mass at least `1/2` contains a
subfamily whose sum of centered representatives stays a definite distance
from every integer. -/
theorem finite_phase_escape {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ)
    (hs : 1 / 2 ≤ ∑ a ∈ s, nearestIntegerDistance (f a)) :
    ∃ t : Finset α, t ⊆ s ∧
      ((1 / 4 ≤ ∑ a ∈ t, centeredFraction (f a) ∧
          ∑ a ∈ t, centeredFraction (f a) ≤ 3 / 4) ∨
       (-3 / 4 ≤ ∑ a ∈ t, centeredFraction (f a) ∧
          ∑ a ∈ t, centeredFraction (f a) ≤ -1 / 4)) := by
  classical
  let p := s.filter (fun a => 0 ≤ centeredFraction (f a))
  let m := s.filter (fun a => centeredFraction (f a) < 0)
  have hsplit : ∑ a ∈ s, nearestIntegerDistance (f a) =
      (∑ a ∈ p, centeredFraction (f a)) +
      (∑ a ∈ m, -centeredFraction (f a)) := by
    change (∑ a ∈ s, nearestIntegerDistance (f a)) =
      (∑ a ∈ s.filter (fun a => 0 ≤ centeredFraction (f a)), centeredFraction (f a)) +
      (∑ a ∈ s.filter (fun a => centeredFraction (f a) < 0), -centeredFraction (f a))
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← abs_centeredFraction]
    by_cases h : 0 ≤ centeredFraction (f a)
    · simp [h, not_lt_of_ge h, abs_of_nonneg h]
    · have hlt : centeredFraction (f a) < 0 := lt_of_not_ge h
      simp [h, hlt, abs_of_neg hlt]
  by_cases hp : 1 / 4 ≤ ∑ a ∈ p, centeredFraction (f a)
  · obtain ⟨t, htp, hlo, hhi⟩ := exists_subset_sum_quarter p
      (fun a => centeredFraction (f a))
      (by intro a ha; exact (Finset.mem_filter.mp ha).2)
      (by intro a ha; exact centeredFraction_le_half (f a)) hp
    exact ⟨t, htp.trans (Finset.filter_subset _ _), Or.inl ⟨hlo, hhi⟩⟩
  · have hm : 1 / 4 ≤ ∑ a ∈ m, -centeredFraction (f a) := by
      rw [hsplit] at hs
      linarith
    obtain ⟨t, htm, hlo, hhi⟩ := exists_subset_sum_quarter m
      (fun a => -centeredFraction (f a))
      (by intro a ha; exact (Finset.mem_filter.mp ha).2.le |> neg_nonneg.mpr)
      (by intro a ha; exact neg_centeredFraction_le_half (f a)) hm
    refine ⟨t, htm.trans (Finset.filter_subset _ _), Or.inr ?_⟩
    simp only [Finset.sum_neg_distrib] at hlo hhi
    constructor <;> linarith

/-- Divergence of a phase series produces a definite subset-sum escape using
members beyond every prescribed cutoff. -/
theorem tail_phase_escape (A : Set ℕ) (θ : ℝ)
    (hdiv : Filter.Tendsto (phasePartialSum A θ)
      (Filter.atTop : Filter ℕ) Filter.atTop)
    (N : ℕ) :
    ∃ s : Finset ℕ,
      (∀ n ∈ s, n ∈ A ∧ N ≤ n) ∧
      ((1 / 4 ≤ ∑ n ∈ s, centeredFraction (θ * (n : ℝ)) ∧
          ∑ n ∈ s, centeredFraction (θ * (n : ℝ)) ≤ 3 / 4) ∨
       (-3 / 4 ≤ ∑ n ∈ s, centeredFraction (θ * (n : ℝ)) ∧
          ∑ n ∈ s, centeredFraction (θ * (n : ℝ)) ≤ -1 / 4)) := by
  classical
  let P : ℕ → Finset ℕ := fun M =>
    (Finset.Icc 1 M).filter (fun n => n ∈ A)
  let base := phasePartialSum A θ (N - 1)
  have hev := Filter.tendsto_atTop.mp hdiv (base + 1 / 2)
  have hevN : ∀ᶠ M : ℕ in Filter.atTop,
      N ≤ M ∧ base + 1 / 2 ≤ phasePartialSum A θ M :=
    (Filter.eventually_ge_atTop N).and hev
  obtain ⟨M, hNM, hM⟩ := hevN.exists
  have hsub : P (N - 1) ⊆ P M := by
    intro n hn
    change n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n ∈ A) at hn
    change n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ A)
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  let s := P M \ P (N - 1)
  have hmass : 1 / 2 ≤
      ∑ n ∈ s, nearestIntegerDistance (θ * (n : ℝ)) := by
    have hdiff := Finset.sum_sdiff_eq_sub (f := fun n : ℕ =>
      nearestIntegerDistance (θ * (n : ℝ))) hsub
    change (∑ n ∈ P M \ P (N - 1),
      nearestIntegerDistance (θ * (n : ℝ))) = _ at hdiff
    have hPM : (∑ n ∈ P M, nearestIntegerDistance (θ * (n : ℝ))) =
        phasePartialSum A θ M := by rfl
    have hP0 : (∑ n ∈ P (N - 1), nearestIntegerDistance (θ * (n : ℝ))) =
        base := by rfl
    change 1 / 2 ≤ ∑ n ∈ P M \ P (N - 1),
      nearestIntegerDistance (θ * (n : ℝ))
    rw [hdiff, hPM, hP0]
    linarith
  obtain ⟨t, hts, ht⟩ := finite_phase_escape s
    (fun n => θ * (n : ℝ)) hmass
  refine ⟨t, ?_, ht⟩
  intro n hn
  have hns : n ∈ s := hts hn
  have hnM : n ∈ P M := (Finset.mem_sdiff.mp hns).1
  have hn0 : n ∉ P (N - 1) := (Finset.mem_sdiff.mp hns).2
  change n ∈ (Finset.Icc 1 M).filter (fun n => n ∈ A) at hnM
  rw [Finset.mem_filter, Finset.mem_Icc] at hnM
  have hnA := hnM.2
  refine ⟨hnA, ?_⟩
  by_contra hnot
  have hnle : n ≤ N - 1 := by omega
  apply hn0
  change n ∈ (Finset.Icc 1 (N - 1)).filter (fun n => n ∈ A)
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hnM.1.1, hnle⟩, hnA⟩

end Erdos254.PhaseEscape


/-! ## TailSemigroup.lean -/

namespace Erdos254.TailSemigroup

open scoped BigOperators Topology

noncomputable section

/-- Finite sums of distinct eligible terms, all beyond a cutoff. -/
def tailSubsetSums {G : Type*} [AddCommMonoid G]
    (A : Set ℕ) (x : ℕ → G) (N : ℕ) : Set G :=
  {g | ∃ s : Finset ℕ,
    (∀ n ∈ s, n ∈ A ∧ N ≤ n) ∧ (∑ n ∈ s, x n) = g}

/-- Points approximable by distinct subset sums beyond every cutoff. -/
def tailLimit {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    (A : Set ℕ) (x : ℕ → G) : Set G :=
  ⋂ N : ℕ, closure (tailSubsetSums A x N)

lemma tailLimit_isClosed {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    (A : Set ℕ) (x : ℕ → G) : IsClosed (tailLimit A x) := by
  exact isClosed_iInter (fun N => isClosed_closure)

lemma zero_mem_tailLimit {G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    (A : Set ℕ) (x : ℕ → G) : 0 ∈ tailLimit A x := by
  rw [tailLimit, Set.mem_iInter]
  intro N
  apply subset_closure
  exact ⟨∅, by simp, by simp⟩

/-- In a translation-invariant metric additive group, the tail-limit set is
closed under addition. Distinctness is preserved by putting the second
approximating finset strictly beyond the first. -/
lemma tailLimit_add_mem {G : Type*} [PseudoMetricSpace G] [AddCommGroup G]
    [IsIsometricVAdd G G]
    (A : Set ℕ) (x : ℕ → G) {u v : G}
    (hu : u ∈ tailLimit A x) (hv : v ∈ tailLimit A x) :
    u + v ∈ tailLimit A x := by
  rw [tailLimit, Set.mem_iInter] at hu hv ⊢
  intro N
  rw [Metric.mem_closure_iff]
  intro ε hε
  have huN := hu N
  rw [Metric.mem_closure_iff] at huN
  obtain ⟨a, ha, hua⟩ := huN (ε / 2) (by positivity)
  obtain ⟨s, hs, hsa⟩ := ha
  let K := max N (s.sup (fun k : ℕ => k) + 1)
  have hvK := hv K
  rw [Metric.mem_closure_iff] at hvK
  obtain ⟨b, hb, hvb⟩ := hvK (ε / 2) (by positivity)
  obtain ⟨t, ht, htb⟩ := hb
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro n hns hnt
    have hnle : n ≤ s.sup (fun k : ℕ => k) :=
      Finset.le_sup (f := fun k : ℕ => k) hns
    have hnK : n < K := by
      dsimp [K]
      omega
    have hKn : K ≤ n := (ht n hnt).2
    omega
  refine ⟨∑ n ∈ s ∪ t, x n, ?_, ?_⟩
  · refine ⟨s ∪ t, ?_, rfl⟩
    intro n hn
    rw [Finset.mem_union] at hn
    rcases hn with hns | hnt
    · exact hs n hns
    · exact ⟨(ht n hnt).1,
        le_trans (le_max_left N (s.sup (fun k : ℕ => k) + 1)) (ht n hnt).2⟩
  · rw [Finset.sum_union hdisj, hsa, htb]
    calc
      dist (u + v) (a + b) ≤ dist (u + v) (a + v) + dist (a + v) (a + b) :=
        dist_triangle _ _ _
      _ = dist u a + dist v b := by
        rw [dist_add_right, dist_add_left]
      _ < ε := by linarith

lemma tailSubsetSums_mono_cutoff {G : Type*} [AddCommMonoid G]
    (A : Set ℕ) (x : ℕ → G) {N M : ℕ} (hNM : N ≤ M) :
    tailSubsetSums A x M ⊆ tailSubsetSums A x N := by
  rintro g ⟨s, hs, rfl⟩
  exact ⟨s, fun n hn => ⟨(hs n hn).1, hNM.trans (hs n hn).2⟩, rfl⟩

/-- If a closed target set meets the actual subset sums beyond every cutoff,
then it meets their common tail-limit set. -/
theorem tailLimit_meets_closed {G : Type*} [TopologicalSpace G]
    [AddCommMonoid G] [CompactSpace G] [T2Space G]
    (A : Set ℕ) (x : ℕ → G) (E : Set G) (hE : IsClosed E)
    (hmeet : ∀ N, (tailSubsetSums A x N ∩ E).Nonempty) :
    (tailLimit A x ∩ E).Nonempty := by
  let K : ℕ → Set G := fun N => closure (tailSubsetSums A x N) ∩ E
  have hKn : ∀ N, (K N).Nonempty := by
    intro N
    obtain ⟨g, hg, hgE⟩ := hmeet N
    exact ⟨g, subset_closure hg, hgE⟩
  have hKclosed : ∀ N, IsClosed (K N) := fun N => isClosed_closure.inter hE
  have hKcompact : ∀ N, IsCompact (K N) := fun N => (hKclosed N).isCompact
  have hKdir : Directed (fun X Y : Set G => X ⊇ Y) K := by
    intro N M
    refine ⟨max N M, ?_, ?_⟩
    · intro g hg
      exact ⟨closure_mono (tailSubsetSums_mono_cutoff A x (le_max_left N M)) hg.1, hg.2⟩
    · intro g hg
      exact ⟨closure_mono (tailSubsetSums_mono_cutoff A x (le_max_right N M)) hg.1, hg.2⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hKdir hKn hKcompact hKclosed
  refine ⟨g, ?_, ?_⟩
  · rw [tailLimit, Set.mem_iInter]
    intro N
    exact (Set.mem_iInter.mp hg N).1
  · exact (Set.mem_iInter.mp hg 0).2

end

end Erdos254.TailSemigroup


/-! ## CircleEscape.lean -/

namespace Erdos254.CircleEscape

open scoped BigOperators Topology
open Erdos254.PhaseEscape Erdos254.TailSemigroup

noncomputable section

private def realEscape : Set ℝ :=
  Set.Icc (1 / 4) (3 / 4) ∪ Set.Icc (-3 / 4) (-1 / 4)

private def circleEscape : Set UnitAddCircle :=
  ((fun z : ℝ => (z : UnitAddCircle)) '' realEscape)

private lemma realEscape_isCompact : IsCompact realEscape := by
  exact isCompact_Icc.union isCompact_Icc

private lemma circleEscape_isClosed : IsClosed circleEscape := by
  exact (realEscape_isCompact.image (AddCircle.continuous_mk' 1)).isClosed

private lemma zero_not_mem_circleEscape : (0 : UnitAddCircle) ∉ circleEscape := by
  rintro ⟨z, hz, hz0⟩
  have hcoe : (z : UnitAddCircle) = 0 := hz0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  have hkz : (k : ℝ) = z := by simpa using hk
  rcases hz with hz | hz
  · have hkpos : (0 : ℤ) < k := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (hkz.symm ▸ hz.1))
    have hklt : k < (1 : ℤ) := by
      exact_mod_cast (lt_of_le_of_lt (hkz.symm ▸ hz.2) (by norm_num : (3 / 4 : ℝ) < 1))
    omega
  · have hkgt : (-1 : ℤ) < k := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < -3 / 4) (hkz.symm ▸ hz.1))
    have hkneg : k < (0 : ℤ) := by
      exact_mod_cast (lt_of_le_of_lt (hkz.symm ▸ hz.2) (by norm_num : (-1 / 4 : ℝ) < 0))
    omega

private lemma coe_centeredFraction (x : ℝ) :
    (centeredFraction x : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [centeredFraction]
  split_ifs
  · rw [← Int.fract_add_floor x]
    simp
  · rw [← Int.fract_add_floor x]
    simp

/-- If the phase series for `qθ` diverges, the common tail-subset-sum limit of
`θn mod 1` contains a point not killed by multiplication by `q`. -/
theorem tailLimit_has_nonzero_qsmul (A : Set ℕ) (θ : ℝ) (q : ℕ)
    (hdiv : Filter.Tendsto (phasePartialSum A ((q : ℝ) * θ))
      (Filter.atTop : Filter ℕ) Filter.atTop) :
    ∃ g ∈ tailLimit A (fun n => ((θ * (n : ℝ) : ℝ) : UnitAddCircle)),
      q • g ≠ 0 := by
  let x : ℕ → UnitAddCircle := fun n => (θ * (n : ℝ) : UnitAddCircle)
  let E : Set UnitAddCircle := (fun g => q • g) ⁻¹' circleEscape
  have hE : IsClosed E := circleEscape_isClosed.preimage (continuous_nsmul q)
  have hmeet : ∀ N, (tailSubsetSums A x N ∩ E).Nonempty := by
    intro N
    obtain ⟨s, hs, hphase⟩ := tail_phase_escape A ((q : ℝ) * θ) hdiv N
    let z := ∑ n ∈ s, centeredFraction (((q : ℝ) * θ) * (n : ℝ))
    have hz : z ∈ realEscape := by
      rcases hphase with hp | hm
      · exact Or.inl hp
      · exact Or.inr hm
    let g : UnitAddCircle := ∑ n ∈ s, x n
    refine ⟨g, ⟨s, hs, rfl⟩, ?_⟩
    change q • g ∈ circleEscape
    refine ⟨z, hz, ?_⟩
    let Q : ℝ →+ UnitAddCircle :=
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
    have hg : g = Q (∑ n ∈ s, θ * (n : ℝ)) := by
      change (∑ n ∈ s, Q (θ * (n : ℝ))) = Q (∑ n ∈ s, θ * (n : ℝ))
      exact (map_sum Q (fun n : ℕ => θ * (n : ℝ)) s).symm
    have hzcoe : (z : UnitAddCircle) =
        Q (∑ n ∈ s, ((q : ℝ) * θ) * (n : ℝ)) := by
      change Q (∑ n ∈ s, centeredFraction (((q : ℝ) * θ) * (n : ℝ))) = _
      rw [map_sum]
      conv_rhs => rw [map_sum]
      apply Finset.sum_congr rfl
      intro n hn
      exact coe_centeredFraction _
    rw [hg, ← map_nsmul Q]
    change (z : UnitAddCircle) = Q (q • ∑ n ∈ s, θ * (n : ℝ))
    rw [hzcoe]
    congr 1
    simp only [nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  obtain ⟨g, hg, hgE⟩ := tailLimit_meets_closed A x E hE hmeet
  refine ⟨g, hg, ?_⟩
  intro hqg
  exact zero_not_mem_circleEscape (hqg ▸ hgE)

end

end Erdos254.CircleEscape


/-! ## TorusCharacterSeparation.lean -/

namespace Erdos254.TorusCharacterSeparation

open scoped Topology ComplexConjugate ENNReal
open Set MeasureTheory Algebra Submodule

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d]

lemma mFourier_add_point (k : d → ℤ) (x y : UnitAddTorus d) :
    UnitAddTorus.mFourier k (x + y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply]
  calc
    (∏ i, fourier (k i) (x i + y i)) =
        ∏ i, (fourier (k i) (x i) * fourier (k i) (y i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add,
        AddCircle.toCircle_add]
      rfl
    _ = (∏ i, fourier (k i) (x i)) * ∏ i, fourier (k i) (y i) :=
      Finset.prod_mul_distrib

lemma integral_mFourier_subgroup_eq_zero (H : AddSubgroup (UnitAddTorus d))
    (μ : Measure H) [μ.IsAddLeftInvariant]
    (k : d → ℤ)
    (hk : ∃ a : H, UnitAddTorus.mFourier k a.1 ≠ 1) :
    ∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ = 0 := by
  obtain ⟨a, ha⟩ := hk
  have htrans := integral_add_left_eq_self
    (μ := μ) (fun h : H => UnitAddTorus.mFourier k h.1) a
  have heq : UnitAddTorus.mFourier k a.1 *
      (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) =
      ∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ := by
    calc
      UnitAddTorus.mFourier k a.1 *
          (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) =
          ∫ h : H, UnitAddTorus.mFourier k a.1 *
            UnitAddTorus.mFourier k h.1 ∂μ := by rw [integral_const_mul]
      _ = ∫ h : H, UnitAddTorus.mFourier k (a + h).1 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with h
        exact (mFourier_add_point k a.1 h.1).symm
      _ = ∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ := htrans
  have hmul : (UnitAddTorus.mFourier k a.1 - 1) *
      (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) = 0 := by
    calc
      _ = UnitAddTorus.mFourier k a.1 *
          (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) -
          ∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ := by ring
      _ = 0 := by rw [heq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ha)

lemma integral_mFourier_univ_eq_zero (k : d → ℤ) (hk : k ≠ 0) :
    ∫ x : UnitAddTorus d, UnitAddTorus.mFourier k x = 0 := by
  have ho := (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier)
    (0 : d → ℤ) k
  rw [if_neg hk.symm] at ho
  simpa only [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, RCLike.star_def, map_one, one_mul, mul_one,
    UnitAddTorus.coeFn_mFourierLp] using ho

/-- Integer Fourier characters separate proper closed subgroups of a finite
unit additive torus. -/
theorem eq_top_of_no_nonzero_annihilator (H : AddSubgroup (UnitAddTorus d))
    (hHclosed : IsClosed (H : Set (UnitAddTorus d)))
    (hann : ∀ k : d → ℤ,
      (∀ h ∈ H, UnitAddTorus.mFourier k h = 1) → k = 0) :
    H = ⊤ := by
  classical
  by_contra hHtop
  letI : IsClosed (H : Set (UnitAddTorus d)) := hHclosed
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  let μ : Measure H := Measure.addHaar
  letI : μ.IsAddLeftInvariant := inferInstance
  letI : IsFiniteMeasure μ := inferInstance
  letI : NeZero μ := inferInstance
  let M : ℝ := μ.real Set.univ
  have hM : 0 < M := measureReal_univ_pos
  have hIntH (k : d → ℤ) :
      (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) =
        if k = 0 then (M : ℂ) else 0 := by
    by_cases hk : k = 0
    · subst k
      simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, if_pos]
      rw [integral_const]
      simp [M]
    · rw [if_neg hk]
      apply integral_mFourier_subgroup_eq_zero H μ k
      by_contra hnone
      have hall : ∀ h ∈ H, UnitAddTorus.mFourier k h = 1 := by
        intro h hh
        have : ¬ UnitAddTorus.mFourier k h ≠ 1 := by
          intro hne
          exact hnone ⟨⟨h, hh⟩, hne⟩
        exact not_ne_iff.mp this
      exact hk (hann k hall)
  have hIntT (k : d → ℤ) :
      (∫ x : UnitAddTorus d, UnitAddTorus.mFourier k x) =
        if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst k
      simp [UnitAddTorus.mFourier_zero]
    · rw [if_neg hk]
      exact integral_mFourier_univ_eq_zero k hk
  have hIntegrableH (f : C(UnitAddTorus d, ℂ)) :
      Integrable (fun h : H => f h.1) μ := by
    refine Integrable.of_bound
      (f.continuous.comp continuous_subtype_val).aestronglyMeasurable ‖f‖ ?_
    filter_upwards [] with h
    exact f.norm_coe_le_norm h.1
  have hIntegrableT (f : C(UnitAddTorus d, ℂ)) :
      Integrable f := by
    refine Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ ?_
    filter_upwards [] with x
    exact f.norm_coe_le_norm x
  let P : C(UnitAddTorus d, ℂ) → Prop := fun f =>
    (∫ h : H, f h.1 ∂μ) = (M : ℂ) * ∫ x : UnitAddTorus d, f x
  have hspan : ∀ f ∈ span ℂ (Set.range UnitAddTorus.mFourier), P f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨k, rfl⟩ := hf
        dsimp [P]
        rw [hIntH, hIntT]
        split_ifs <;> simp
    | zero => simp [P]
    | add f g hf hg hPf hPg =>
        dsimp [P] at hPf hPg ⊢
        rw [integral_add (hIntegrableH f) (hIntegrableH g),
          integral_add (hIntegrableT f) (hIntegrableT g), hPf, hPg]
        ring
    | smul c f hf hPf =>
        dsimp [P] at hPf ⊢
        rw [integral_const_mul, integral_const_mul, hPf]
        ring
  have hHne : (H : Set (UnitAddTorus d)) ≠ Set.univ := by
    intro hset
    apply hHtop
    exact SetLike.coe_injective hset
  have hcomp : ((H : Set (UnitAddTorus d))ᶜ).Nonempty :=
    Set.nonempty_compl.mpr hHne
  let gr : C(UnitAddTorus d, ℝ) :=
    ⟨fun x => Metric.infDist x (H : Set (UnitAddTorus d)),
      Metric.continuous_infDist_pt _⟩
  have hgrInt : Integrable gr := by
    refine Integrable.of_bound gr.continuous.aestronglyMeasurable ‖gr‖ ?_
    filter_upwards [] with x
    exact gr.norm_coe_le_norm x
  have hsupp : Function.support gr = (H : Set (UnitAddTorus d))ᶜ := by
    ext x
    rw [Function.mem_support, Set.mem_compl_iff]
    change Metric.infDist x (H : Set (UnitAddTorus d)) ≠ 0 ↔ x ∉ H
    exact not_congr (hHclosed.mem_iff_infDist_zero ⟨0, H.zero_mem⟩).symm
  let c : ℝ := ∫ x : UnitAddTorus d, gr x
  have hc : 0 < c := by
    dsimp [c, gr]
    rw [integral_pos_iff_support_of_nonneg (fun x => Metric.infDist_nonneg)
      hgrInt]
    have hsupp' : Function.support (fun x : UnitAddTorus d =>
        Metric.infDist x (H : Set (UnitAddTorus d))) =
        (H : Set (UnitAddTorus d))ᶜ := by
      ext x
      rw [Function.mem_support, Set.mem_compl_iff]
      exact not_congr (hHclosed.mem_iff_infDist_zero ⟨0, H.zero_mem⟩).symm
    rw [hsupp']
    exact (hHclosed.isOpen_compl.measure_pos volume hcomp)
  let fc : C(UnitAddTorus d, ℂ) :=
    ⟨fun x => (gr x : ℂ), Complex.continuous_ofReal.comp gr.continuous⟩
  have hfcInt : Integrable fc := hIntegrableT fc
  have hfcIntegral : (∫ x : UnitAddTorus d, fc x) = (c : ℂ) := by
    have hmap := Complex.ofRealCLM.integral_comp_comm hgrInt
    exact hmap
  have hfcl : fc ∈ closure
      ((span ℂ (Set.range UnitAddTorus.mFourier) :
        Submodule ℂ C(UnitAddTorus d, ℂ)) : Set C(UnitAddTorus d, ℂ)) := by
    change fc ∈ (span ℂ (Set.range UnitAddTorus.mFourier)).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  rw [Metric.mem_closure_iff] at hfcl
  obtain ⟨p, hpSpan, hdist⟩ := hfcl (c / 4) (by positivity)
  have hpEq := hspan p hpSpan
  have hpoint : ∀ x, ‖p x - fc x‖ < c / 4 := by
    intro x
    exact (ContinuousMap.norm_coe_le_norm (p - fc) x).trans_lt
      (by simpa [dist_eq_norm, norm_sub_rev] using hdist)
  have hfcH : ∀ h : H, fc h.1 = 0 := by
    intro h
    change (Metric.infDist h.1 (H : Set (UnitAddTorus d)) : ℂ) = 0
    rw [Metric.infDist_zero_of_mem h.2]
    norm_num
  have hboundH : ‖∫ h : H, p h.1 ∂μ‖ ≤ (c / 4) * M := by
    apply (norm_integral_le_of_norm_le_const (μ := μ))
    filter_upwards [] with h
    have := (hpoint h.1).le
    simpa [hfcH h] using this
  have hboundT : ‖(∫ x : UnitAddTorus d, p x) - (c : ℂ)‖ ≤ c / 4 := by
    rw [← hfcIntegral, ← integral_sub (hIntegrableT p) hfcInt]
    have hb := norm_integral_le_of_norm_le_const
      (μ := (volume : Measure (UnitAddTorus d)))
      (Filter.Eventually.of_forall fun x => (hpoint x).le)
    simpa using hb
  have hnormP : ‖∫ x : UnitAddTorus d, p x‖ ≤ c / 4 := by
    rw [hpEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM] at hboundH
    have hm : M * ‖∫ x : UnitAddTorus d, p x‖ ≤ M * (c / 4) := by
      simpa [mul_comm] using hboundH
    exact (mul_le_mul_iff_right₀ hM).mp hm
  have hc_le : c ≤ c / 2 := by
    have htri := norm_le_norm_add_norm_sub
      (∫ x : UnitAddTorus d, p x) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at htri
    linarith [hboundT, hnormP]
  linarith

/-- A point outside a closed torus subgroup is separated from it by an integer
Fourier character. -/
theorem exists_character_separating_point (H : AddSubgroup (UnitAddTorus d))
    (hHclosed : IsClosed (H : Set (UnitAddTorus d)))
    {x : UnitAddTorus d} (hx : x ∉ H) :
    ∃ k : d → ℤ,
      (∀ h ∈ H, UnitAddTorus.mFourier k h = 1) ∧
      UnitAddTorus.mFourier k x ≠ 1 := by
  classical
  by_contra hnone
  have hforce : ∀ k : d → ℤ,
      (∀ h ∈ H, UnitAddTorus.mFourier k h = 1) →
      UnitAddTorus.mFourier k x = 1 := by
    intro k hk
    by_contra hkx
    exact hnone ⟨k, hk, hkx⟩
  letI : IsClosed (H : Set (UnitAddTorus d)) := hHclosed
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  let μ : Measure H := Measure.addHaar
  letI : μ.IsAddLeftInvariant := inferInstance
  letI : IsFiniteMeasure μ := inferInstance
  letI : NeZero μ := inferInstance
  let M : ℝ := μ.real Set.univ
  have hM : 0 < M := measureReal_univ_pos
  have hcharShift (k : d → ℤ) :
      (∫ h : H, UnitAddTorus.mFourier k (x + h.1) ∂μ) =
      UnitAddTorus.mFourier k x *
        ∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with h
    exact mFourier_add_point k x h.1
  have hcharEq (k : d → ℤ) :
      (∫ h : H, UnitAddTorus.mFourier k h.1 ∂μ) =
      ∫ h : H, UnitAddTorus.mFourier k (x + h.1) ∂μ := by
    by_cases htriv : ∀ h ∈ H, UnitAddTorus.mFourier k h = 1
    · have hkx := hforce k htriv
      rw [hcharShift, hkx, one_mul]
    · have hex : ∃ a : H, UnitAddTorus.mFourier k a.1 ≠ 1 := by
        push Not at htriv
        obtain ⟨a, haH, ha⟩ := htriv
        exact ⟨⟨a, haH⟩, ha⟩
      have hz := integral_mFourier_subgroup_eq_zero H μ k hex
      rw [hcharShift, hz, mul_zero]
  have hIntegrable0 (f : C(UnitAddTorus d, ℂ)) :
      Integrable (fun h : H => f h.1) μ := by
    refine Integrable.of_bound
      (f.continuous.comp continuous_subtype_val).aestronglyMeasurable ‖f‖ ?_
    filter_upwards [] with h
    exact f.norm_coe_le_norm h.1
  have hIntegrableX (f : C(UnitAddTorus d, ℂ)) :
      Integrable (fun h : H => f (x + h.1)) μ := by
    refine Integrable.of_bound
      (f.continuous.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
      ‖f‖ ?_
    filter_upwards [] with h
    exact f.norm_coe_le_norm (x + h.1)
  let P : C(UnitAddTorus d, ℂ) → Prop := fun f =>
    (∫ h : H, f h.1 ∂μ) = ∫ h : H, f (x + h.1) ∂μ
  have hspan : ∀ f ∈ span ℂ (Set.range UnitAddTorus.mFourier), P f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
        obtain ⟨k, rfl⟩ := hf
        exact hcharEq k
    | zero => simp [P]
    | add f g hf hg hPf hPg =>
        dsimp [P] at hPf hPg ⊢
        rw [integral_add (hIntegrable0 f) (hIntegrable0 g),
          integral_add (hIntegrableX f) (hIntegrableX g), hPf, hPg]
    | smul c f hf hPf =>
        dsimp [P] at hPf ⊢
        rw [integral_const_mul, integral_const_mul, hPf]
  let gr : C(UnitAddTorus d, ℝ) :=
    ⟨fun y => Metric.infDist y (H : Set (UnitAddTorus d)),
      Metric.continuous_infDist_pt _⟩
  have hgr0 : ∀ h : H, gr h.1 = 0 := fun h => Metric.infDist_zero_of_mem h.2
  have hnotmem : ∀ h : H, x + h.1 ∉ H := by
    intro h hxh
    apply hx
    have := H.sub_mem hxh h.2
    simpa using this
  have hgrXpos : ∀ h : H, 0 < gr (x + h.1) := by
    intro h
    change 0 < Metric.infDist (x + h.1) (H : Set (UnitAddTorus d))
    exact (hHclosed.notMem_iff_infDist_pos ⟨0, H.zero_mem⟩).mp (hnotmem h)
  have hgrXInt : Integrable (fun h : H => gr (x + h.1)) μ := by
    refine Integrable.of_bound
      (gr.continuous.comp (continuous_const.add continuous_subtype_val)).aestronglyMeasurable
      ‖gr‖ ?_
    filter_upwards [] with h
    exact gr.norm_coe_le_norm (x + h.1)
  let c : ℝ := ∫ h : H, gr (x + h.1) ∂μ
  have hc : 0 < c := by
    dsimp [c]
    rw [integral_pos_iff_support_of_nonneg (fun h => (hgrXpos h).le) hgrXInt]
    have hsupp : Function.support (fun h : H => gr (x + h.1)) = Set.univ := by
      ext h
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (hgrXpos h).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  let fc : C(UnitAddTorus d, ℂ) :=
    ⟨fun y => (gr y : ℂ), Complex.continuous_ofReal.comp gr.continuous⟩
  have hfcl : fc ∈ closure
      ((span ℂ (Set.range UnitAddTorus.mFourier) :
        Submodule ℂ C(UnitAddTorus d, ℂ)) : Set C(UnitAddTorus d, ℂ)) := by
    change fc ∈ (span ℂ (Set.range UnitAddTorus.mFourier)).topologicalClosure
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  rw [Metric.mem_closure_iff] at hfcl
  obtain ⟨p, hpSpan, hdist⟩ := hfcl (c / (4 * M)) (by positivity)
  have hpEq := hspan p hpSpan
  have hpoint : ∀ y, ‖p y - fc y‖ < c / (4 * M) := by
    intro y
    exact (ContinuousMap.norm_coe_le_norm (p - fc) y).trans_lt
      (by simpa [dist_eq_norm, norm_sub_rev] using hdist)
  have hbound0 : ‖∫ h : H, p h.1 ∂μ‖ ≤ c / 4 := by
    have hb := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun h : H => (hpoint h.1).le)
    have hzero : (∫ h : H, fc h.1 ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with h
      change (gr h.1 : ℂ) = 0
      rw [hgr0 h]
      norm_num
    calc
      ‖∫ h : H, p h.1 ∂μ‖ =
          ‖(∫ h : H, p h.1 ∂μ) - ∫ h : H, fc h.1 ∂μ‖ := by rw [hzero, sub_zero]
      _ = ‖∫ h : H, p h.1 - fc h.1 ∂μ‖ := by
        rw [integral_sub (hIntegrable0 p) (hIntegrable0 fc)]
      _ ≤ (c / (4 * M)) * M := hb
      _ = c / 4 := by field_simp
  have hfcXIntegral : (∫ h : H, fc (x + h.1) ∂μ) = (c : ℂ) := by
    have hmap := Complex.ofRealCLM.integral_comp_comm hgrXInt
    exact hmap
  have hboundX : ‖(∫ h : H, p (x + h.1) ∂μ) - (c : ℂ)‖ ≤ c / 4 := by
    rw [← hfcXIntegral, ← integral_sub (hIntegrableX p) (hIntegrableX fc)]
    have hb := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun h : H => (hpoint (x + h.1)).le)
    calc
      ‖∫ h : H, p (x + h.1) - fc (x + h.1) ∂μ‖ ≤
          (c / (4 * M)) * M := hb
      _ = c / 4 := by field_simp
  have hc_le : c ≤ c / 2 := by
    have htri := norm_le_norm_add_norm_sub
      (∫ h : H, p h.1 ∂μ) (c : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, hpEq] at htri
    have hbound0' : ‖∫ h : H, p (x + h.1) ∂μ‖ ≤ c / 4 := by
      rw [← hpEq]
      exact hbound0
    linarith [hbound0', hboundX]
  linarith

end

end Erdos254.TorusCharacterSeparation


/-! ## CompactSemigroup.lean -/

namespace Erdos254.CompactSemigroup

/-- A nonempty closed subset of a compact topological additive group which is
closed under addition is the carrier of an additive subgroup. -/
theorem compact_add_subsemigroup_is_addSubgroup
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalAddGroup G]
    (S : Set G) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) :
    ∃ H : AddSubgroup G, (H : Set G) = S := by
  obtain ⟨e, heS, he⟩ := exists_idempotent_in_compact_add_subsemigroup
    (fun r => continuous_id.add continuous_const) S hne hclosed.isCompact hadd
  have he0 : e = 0 := by
    apply add_left_cancel (a := e)
    simpa using he
  have hzero : (0 : G) ∈ S := he0 ▸ heS
  let M : AddSubmonoid G :=
    { carrier := S
      zero_mem' := hzero
      add_mem' := fun hx hy => hadd _ hx _ hy }
  have hneg : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hxgen : x ∈ AddSubgroup.closure ({x} : Set G) :=
      AddSubgroup.subset_closure (Set.mem_singleton x)
    have hnxgen : -x ∈ AddSubgroup.closure ({x} : Set G) :=
      (AddSubgroup.closure ({x} : Set G)).neg_mem hxgen
    have hnxclGroup : -x ∈ closure (AddSubgroup.closure ({x} : Set G) : Set G) :=
      subset_closure hnxgen
    have hnxclMonoid : -x ∈ closure (AddSubmonoid.closure ({x} : Set G) : Set G) := by
      rw [closure_addSubmonoidClosure_eq_closure_addSubgroupClosure]
      exact hnxclGroup
    have hmono : (AddSubmonoid.closure ({x} : Set G) : Set G) ⊆ S := by
      intro y hy
      exact (AddSubmonoid.closure_le.mpr (by simpa [M] using hx) :
        AddSubmonoid.closure ({x} : Set G) ≤ M) hy
    exact (closure_minimal hmono hclosed) hnxclMonoid
  let H : AddSubgroup G :=
    { carrier := S
      zero_mem' := hzero
      add_mem' := fun hx hy => hadd _ hx _ hy
      neg_mem' := fun hx => hneg _ hx }
  exact ⟨H, rfl⟩

end Erdos254.CompactSemigroup


/-! ## TorusOrbit.lean -/

namespace Erdos254.TorusOrbit

open scoped BigOperators Topology
open Erdos254.TorusCharacterSeparation
open Erdos254.CompactSemigroup Erdos254.TailSemigroup

noncomputable section

variable {d : Type*} [Fintype d]

/-- The additive-circle character associated to an integer vector. -/
def torusChar (k : d → ℤ) : UnitAddTorus d →ₜ+ UnitAddCircle := by
  classical
  let f : UnitAddTorus d →+ UnitAddCircle :=
    { toFun := fun y => ∑ i, k i • y i
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, zsmul_add, Finset.sum_add_distrib] }
  exact ContinuousAddMonoidHom.mk f <| continuous_finsetSum Finset.univ fun i hi =>
    (continuous_apply i).zsmul (k i)

lemma mFourier_eq_torusChar_toCircle (k : d → ℤ) (y : UnitAddTorus d) :
    UnitAddTorus.mFourier k y = ((torusChar k y).toCircle : ℂ) := by
  classical
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, torusChar]
  have haux : ∀ s : Finset d,
      (∏ i ∈ s, ((k i • y i).toCircle : ℂ)) =
        (((∑ i ∈ s, k i • y i : UnitAddCircle).toCircle) : ℂ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, AddCircle.toCircle_add,
          Circle.coe_mul, ih]
  exact haux Finset.univ

lemma torusChar_phase (k : d → ℤ) (α : d → ℝ) :
    torusChar k (fun i => (α i : UnitAddCircle)) =
      ((∑ i, (k i : ℝ) * α i : ℝ) : UnitAddCircle) := by
  classical
  let Q : ℝ →+ UnitAddCircle :=
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change (∑ i, k i • Q (α i)) = Q (∑ i, (k i : ℝ) * α i)
  calc
    (∑ i, k i • Q (α i)) = ∑ i, Q (k i • α i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (map_zsmul Q (k i) (α i)).symm
    _ = Q (∑ i, k i • α i) := (map_sum Q (fun i => k i • α i) Finset.univ).symm
    _ = Q (∑ i, (k i : ℝ) * α i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [zsmul_eq_mul]

end
end Erdos254.TorusOrbit


/-! ## FiniteCoinCover.lean -/

namespace Erdos254.FiniteCoinCover

open scoped BigOperators

/-- The subset sums of `s` have no downward gap larger than `K` throughout
`[0, sum s]`. -/
def HasSubsetSumGapsAtMost (s : Finset ℕ) (K : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ ∑ a ∈ s, a →
    ∃ t : Finset ℕ, t ⊆ s ∧ (∑ a ∈ t, a) ≤ n ∧ n ≤ (∑ a ∈ t, a) + K

lemma empty_hasSubsetSumGapsAtMost (K : ℕ) :
    HasSubsetSumGapsAtMost ∅ K := by
  intro n hn
  refine ⟨∅, by simp, by simp, ?_⟩
  simp at hn ⊢
  omega

/-- Adjoining a coin no larger than the old total plus `K` preserves the
`K`-gap property. -/
lemma insert_hasSubsetSumGapsAtMost {s : Finset ℕ} {a K : ℕ} (ha : a ∉ s)
    (hs : HasSubsetSumGapsAtMost s K)
    (haBound : a ≤ (∑ x ∈ s, x) + K) :
    HasSubsetSumGapsAtMost (insert a s) K := by
  intro n hn
  rw [Finset.sum_insert ha] at hn
  by_cases hnold : n ≤ ∑ x ∈ s, x
  · obtain ⟨t, hts, htlo, hthi⟩ := hs n hnold
    exact ⟨t, hts.trans (Finset.subset_insert a s), htlo, hthi⟩
  by_cases han : a ≤ n
  · have htarget : n - a ≤ ∑ x ∈ s, x := by omega
    obtain ⟨t, hts, htlo, hthi⟩ := hs (n - a) htarget
    refine ⟨insert a t, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (Finset.mem_insert_self _ _) <|
        hts.trans (Finset.subset_insert a s)
    · rw [Finset.sum_insert (fun hat => ha (hts hat))]
      omega
    · rw [Finset.sum_insert (fun hat => ha (hts hat))]
      omega
  · refine ⟨s, Finset.subset_insert a s, Nat.le_of_not_ge hnold, ?_⟩
    omega

/-- If every coin is at most `K` plus the sum of the smaller coins, then all
subset-sum gaps up to the total are at most `K`. -/
theorem finite_prefix_bound_gives_bounded_gaps (s : Finset ℕ) (K : ℕ)
    (hgrowth : ∀ a ∈ s, a ≤ (∑ x ∈ s.filter (fun x => x < a), x) + K) :
    HasSubsetSumGapsAtMost s K := by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs0 : s = ∅
  · subst s
    exact empty_hasSubsetSumGapsAtMost K
  · let a := s.max' (Finset.nonempty_iff_ne_empty.mpr hs0)
    let r := s.erase a
    have haS : a ∈ s := Finset.max'_mem s _
    have har : a ∉ r := by simp [r]
    have hrs : r ⊂ s := Finset.erase_ssubset haS
    have hless : ∀ x ∈ r, x < a := by
      intro x hxr
      have hxS : x ∈ s := (Finset.mem_erase.mp hxr).2
      have hxle : x ≤ a := Finset.le_max' s x hxS
      have hxne : x ≠ a := (Finset.mem_erase.mp hxr).1
      omega
    have hfilter : s.filter (fun x => x < a) = r := by
      ext x
      simp only [Finset.mem_filter]
      change (x ∈ s ∧ x < a) ↔ x ∈ s.erase a
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hxa⟩
        exact ⟨by omega, hxS⟩
      · rintro ⟨hxa, hxS⟩
        have hxr : x ∈ r := by
          change x ∈ s.erase a
          exact Finset.mem_erase.mpr ⟨hxa, hxS⟩
        exact ⟨hxS, hless x hxr⟩
    have haBound : a ≤ (∑ x ∈ r, x) + K := by
      rw [← hfilter]
      exact hgrowth a haS
    have hgrowthR : ∀ b ∈ r,
        b ≤ (∑ x ∈ r.filter (fun x => x < b), x) + K := by
      intro b hb
      have hbS : b ∈ s := (Finset.mem_erase.mp hb).2
      have hfilters : r.filter (fun x => x < b) = s.filter (fun x => x < b) := by
        ext x
        simp only [Finset.mem_filter]
        change (x ∈ s.erase a ∧ x < b) ↔ (x ∈ s ∧ x < b)
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨⟨hxa, hxS⟩, hxb⟩
          exact ⟨hxS, hxb⟩
        · rintro ⟨hxS, hxb⟩
          exact ⟨⟨by
            have hba : b < a := hless b hb
            omega, hxS⟩, hxb⟩
      rw [hfilters]
      exact hgrowth b hbS
    have hcoverR : HasSubsetSumGapsAtMost r K := ih r hrs hgrowthR
    have hins := insert_hasSubsetSumGapsAtMost har hcoverR haBound
    simpa [r, Finset.insert_erase haS] using hins

end Erdos254.FiniteCoinCover


/-! ## InfiniteCoinCover.lean -/

namespace Erdos254.InfiniteCoinCover

open scoped BigOperators
open Erdos254.FiniteCoinCover

noncomputable section

/-- Positive members of `B` not exceeding `M`. -/
def coinsUpTo (B : Set ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun b => b ∈ B)

/-- Positive members of `B` strictly smaller than `b`. -/
def smallerCoins (B : Set ℕ) (b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 b).filter (fun x => x ∈ B)

lemma coinsUpTo_filter_lt {B : Set ℕ} {M b : ℕ} (hbM : b ≤ M) :
    (coinsUpTo B M).filter (fun x => x < b) = smallerCoins B b := by
  classical
  ext x
  constructor
  · intro hx
    have hxOuter := Finset.mem_filter.mp hx
    have hxCoin := Finset.mem_filter.mp hxOuter.1
    exact Finset.mem_filter.mpr ⟨
      Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hxCoin.1).1, hxOuter.2⟩,
      hxCoin.2⟩
  · intro hx
    have hxSmall := Finset.mem_filter.mp hx
    have hxIco := Finset.mem_Ico.mp hxSmall.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxIco.1, ?_⟩,
      hxSmall.2⟩, hxIco.2⟩
    exact hxIco.2.le.trans hbM

/-- An infinite set of positive natural numbers has unbounded finite-prefix
sum. -/
lemma infinite_prefixSum_unbounded {B : Set ℕ} (hB : B.Infinite) :
    ∀ n : ℕ, ∃ M : ℕ, n ≤ ∑ b ∈ coinsUpTo B M, b := by
  intro n
  obtain ⟨b, hbB, hnb⟩ := hB.exists_gt n
  refine ⟨b, ?_⟩
  have hbmem : b ∈ coinsUpTo B b := by
    simp only [coinsUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, hbB⟩
  calc
    n ≤ b := Nat.le_of_lt hnb
    _ = ∑ x ∈ ({b} : Finset ℕ), x := by simp
    _ ≤ ∑ x ∈ coinsUpTo B b, x :=
      Finset.sum_le_sum_of_subset (by simpa using hbmem)

/-- The Burr--Erdős prefix-growth condition implies that the distinct subset
sums are syndetic (in the one-sided, downward-gap formulation). -/
theorem infinite_prefix_growth_gives_syndetic_subsetSums
    (B : Set ℕ) (K : ℕ) (hB : B.Infinite)
    (hgrowth : ∀ b ∈ B, 1 ≤ b →
      b ≤ (∑ x ∈ smallerCoins B b, x) + K) :
    ∀ n : ℕ, ∃ t : Finset ℕ,
      (∀ b ∈ t, b ∈ B) ∧
      (∑ b ∈ t, b) ≤ n ∧ n ≤ (∑ b ∈ t, b) + K := by
  classical
  intro n
  obtain ⟨M, hnM⟩ := infinite_prefixSum_unbounded hB n
  let s := coinsUpTo B M
  have hfiniteGrowth : ∀ b ∈ s,
      b ≤ (∑ x ∈ s.filter (fun x => x < b), x) + K := by
    intro b hb
    have hbdata : 1 ≤ b ∧ b ≤ M ∧ b ∈ B := by
      simpa [s, coinsUpTo, and_assoc] using hb
    rw [coinsUpTo_filter_lt hbdata.2.1]
    exact hgrowth b hbdata.2.2 hbdata.1
  obtain ⟨t, hts, htlo, hthi⟩ :=
    finite_prefix_bound_gives_bounded_gaps s K hfiniteGrowth n hnM
  refine ⟨t, ?_, htlo, hthi⟩
  intro b hbt
  have hbs : b ∈ s := hts hbt
  change b ∈ coinsUpTo B M at hbs
  exact (Finset.mem_filter.mp hbs).2

end

end Erdos254.InfiniteCoinCover

/-! ## Packing -/

section
open Finset Filter
open scoped BigOperators
noncomputable section

namespace AGrowth

/-- A finite sum of distinct members landing in the set must use its target. -/
def Free (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ u : Finset ℕ, (↑u : Set ℕ) ⊆ S → (∑ y ∈ u, y) = x → x ∈ u

/-- Index zero denotes the first term. Positivity also follows from the empty sum. -/
def ASeq (a : ℕ → ℕ) : Prop := StrictMono a ∧ Free (Set.range a)

def Grows (a F : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ n, a n ≤ K * (n+1)^2 * F (n+1)

def Mild (a : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ n, a n ^ 3 ≤ K * (n+1)^7

variable {a : ℕ → ℕ} {S : Set ℕ}

lemma Free.pos (f : Free S) {x : ℕ} (hx : x ∈ S) : 0 < x := by
  by_contra! h
  have h0 := f x hx ∅ (by simp) (by simp; omega)
  simp at h0

lemma ASeq.pos (h : ASeq a) (n : ℕ) : 0 < a n := h.2.pos ⟨n, rfl⟩

lemma ASeq.index (h : ASeq a) (n : ℕ) : n + 1 ≤ a n := by
  induction n with
  | zero => exact h.pos 0
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h.1 (Nat.lt_succ_self n)))

lemma Free.mono (f : Free S) {R : Set ℕ} (h : R ⊆ S) : Free R :=
  fun x hx u hu => f x (h hx) u (hu.trans h)

lemma ASeq.subseq (h : ASeq a) {b : ℕ → ℕ} (hb : StrictMono b) :
    ASeq (a ∘ b) := ⟨h.1.comp hb, h.2.mono (Set.range_comp_subset_range b a)⟩

/-- Add one whole translate at a time, retaining a subset of P as provenance. -/
lemma Free.rows (f : Free S) (P Y : Finset ℕ) (hP : (↑P : Set ℕ) ⊆ S)
    (hY : (↑Y : Set ℕ) ⊆ S) (hdis : Disjoint P Y) :
    ∃ T : Finset ℕ, T.card = (P.card + 1) * Y.card ∧
      ∀ z ∈ T, ∃ y ∈ Y, ∃ u ⊆ P, z = (∑ v ∈ u, v) + y := by
  induction P using Finset.induction_on with
  | empty => exact ⟨Y, by simp, fun z hz => ⟨z, hz, ∅, by simp, by simp⟩⟩
  | @insert x P hx ih =>
    have hp : (↑P : Set ℕ) ⊆ S :=
      fun y hy => hP (mem_insert.mpr (Or.inr hy))
    obtain ⟨T, hT, hr⟩ := ih hp (Disjoint.mono_left (subset_insert x P) hdis)
    let b := ∑ v ∈ insert x P, v
    let U := Y.image (fun y => b + y)
    have hu : U.card = Y.card := card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
    have hd : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro z hz hzu
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hzu
      obtain ⟨y, hy, u, huP, heq⟩ := hr _ hz
      let v := insert x P \ u
      have hv : v ⊆ insert x P := sdiff_subset
      have hvw : w ∉ v := fun hwv => Finset.disjoint_left.mp hdis (hv hwv) hw
      have hxv : x ∈ v := mem_sdiff.mpr ⟨mem_insert_self _ _, fun h => hx (huP h)⟩
      have hsum : (∑ j ∈ v, j) + (∑ j ∈ u, j) = b :=
        sum_sdiff (huP.trans (subset_insert x P))
      have hpos : 0 < ∑ j ∈ v, j := lt_of_lt_of_le (f.pos (hP (hv hxv)))
        (single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hxv)
      have hyv : y ∉ v := fun hyv => Finset.disjoint_left.mp hdis (hv hyv) hy
      have hs : (↑(insert w v) : Set ℕ) ⊆ S := by
        intro m hm
        rcases mem_insert.mp hm with rfl | h
        · exact hY hw
        · exact hP (hv h)
      have hyi := f y (hY hy) (insert w v) hs (by rw [sum_insert hvw]; omega)
      rcases mem_insert.mp hyi with h | h
      · omega
      · exact hyv h
    refine ⟨T ∪ U, ?_, ?_⟩
    · rw [card_union_of_disjoint hd, hu, hT, card_insert_of_notMem hx]
      ring
    intro z hz
    rcases mem_union.mp hz with ht | ht
    · obtain ⟨y, hy, u, huP, heq⟩ := hr z ht
      exact ⟨y, hy, u, huP.trans (subset_insert x P), heq⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      exact ⟨y, hy, insert x P, Subset.rfl, rfl⟩

lemma Free.pack (f : Free S) (P Y : Finset ℕ) (hP : (↑P : Set ℕ) ⊆ S)
    (hY : (↑Y : Set ℕ) ⊆ S) (hdis : Disjoint P Y)
    {d A B : ℕ} (hd : 0 < d) (hp : ∀ p ∈ P, d ∣ p ∧ p ≤ A)
    (hy : ∀ y ∈ Y, d ∣ y ∧ y ≤ B) :
    d * ((P.card + 1) * Y.card) ≤ P.card * A + B := by
  obtain ⟨T, hT, hr⟩ := f.rows P Y hP hY hdis
  have hprop : ∀ z ∈ T, 0 < z ∧ d ∣ z ∧ z ≤ P.card * A + B := by
    intro z hz
    obtain ⟨y, hyY, u, huP, rfl⟩ := hr z hz
    refine ⟨Nat.add_pos_right _ (f.pos (hY hyY)),
      dvd_add (dvd_sum (fun i hi => (hp i (huP hi)).1)) (hy y hyY).1, ?_⟩
    refine Nat.add_le_add ((sum_le_sum_of_subset huP).trans ?_) (hy y hyY).2
    simpa using sum_le_card_nsmul P (fun i => i) A (fun i hi => (hp i hi).2)
  have hc : T.card ≤ (Finset.Icc 1 ((P.card * A + B) / d)).card := by
    apply card_le_card_of_injOn (fun z => z / d)
    · intro z hz
      obtain ⟨hpos, hdiv, hle⟩ := hprop z hz
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hpos hdiv),
        Nat.div_le_div_right hle⟩
    · intro x hx y hy heq
      change x / d = y / d at heq
      rw [← Nat.div_mul_cancel (hprop x hx).2.1, ← Nat.div_mul_cancel (hprop y hy).2.1, heq]
  rw [Nat.card_Icc, Nat.add_sub_cancel, hT] at hc
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hd).mp hc

end AGrowth
end
end


/-! ## Scarcity -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ}

def misses (a : ℕ → ℕ) (d n : ℕ) : ℕ :=
  ((range n).filter (fun i => ¬d ∣ a i)).card

lemma misses_mono {n m : ℕ} (a : ℕ → ℕ) (d : ℕ) (h : n ≤ m) :
    misses a d n ≤ misses a d m :=
  card_le_card (filter_subset_filter _ (range_mono h))

def multiples (a : ℕ → ℕ) (d n : ℕ) : Finset ℕ :=
  ((range n).filter (fun i => d ∣ a i)).image a

lemma ASeq.multiple_count (h : ASeq a) (d n : ℕ) :
    (multiples a d n).card + misses a d n = n := by
  unfold multiples misses
  rw [card_image_of_injective _ h.1.injective, card_filter_add_card_filter_not,
    card_range]

lemma ASeq.multiple_prop (h : ASeq a) {d n x : ℕ} (hx : x ∈ multiples a d n) :
    x ∈ Set.range a ∧ d ∣ x ∧ x ≤ a (n-1) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨hi, hdiv⟩ := mem_filter.mp hi
  have := mem_range.mp hi
  exact ⟨⟨i, rfl⟩, hdiv, h.1.monotone (by omega)⟩

lemma ASeq.crowd (h : ASeq a) {d : ℕ} (hd : 0 < d) (r n : ℕ) :
    d * ((r - misses a d r) * (n - misses a d n - r)) ≤ r * a (r-1) + a (n-1) := by
  let P := multiples a d r
  let Y := multiples a d n \ P
  have hc : P.card + misses a d r = r := h.multiple_count d r
  have hc' : n ≤ Y.card + P.card + misses a d n := by
    have hi : (multiples a d n).card ≤ Y.card + P.card := card_le_card_sdiff_add_card
    have hj := h.multiple_count d n
    omega
  have hP : (↑P : Set ℕ) ⊆ Set.range a := fun _ hx => (h.multiple_prop hx).1
  have hsub : Y ⊆ multiples a d n := sdiff_subset
  have hY : (↑Y : Set ℕ) ⊆ Set.range a :=
    fun _ hx => (h.multiple_prop (hsub hx)).1
  have hp := h.2.pack P Y hP hY (Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)) hd (A := a (r-1)) (B := a (n-1))
    (fun _ hx => (h.multiple_prop hx).2)
    (fun _ hx => (h.multiple_prop (hsub hx)).2)
  exact le_trans (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
    (hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _))

lemma ASeq.translate_bound (h : ASeq a) (r n : ℕ) :
    r * (n - r) ≤ r * a (r-1) + a (n-1) := by
  simpa [misses] using h.crowd (d := 1) (by decide) r n

lemma Mild.prefix {K : ℕ} (hc : ∀ n, a n ^ 3 ≤ K * (n+1)^7)
    {n : ℕ} (hn : n > 0) :
    a (n-1) ^ 3 ≤ K * n^7 := by
  simpa [Nat.sub_add_cancel hn] using hc (n-1)


private lemma pick_length {K d A : ℕ} (hK : 1 ≤ K) (hd : 0 < d)
    (ha : A^3 ≤ K * (2*d)^7) :
    ∃ L : ℕ, 8*d ≤ L ∧ 8*A ≤ d*L ∧
      L^3 ≤ (24^3*128*K) * d^4 := by
  let L := 8*(A/d + d + 1)
  refine ⟨L, Nat.mul_le_mul_left 8 (Nat.le.step (Nat.le_add_left d (A/d))), ?_, ?_⟩
  · have h : A < d*(A/d + 1) := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      |>.trans_le (le_of_eq (mul_comm _ _))
    unfold L
    nlinarith
  let M := max A (d^2)
  have hm : M^3 ≤ 128*K*d^7 := by
    dsimp [M]
    rcases le_total A (d^2) with hl | hl
    · rw [max_eq_right hl, ← pow_mul]
      exact le_trans (Nat.pow_le_pow_right hd (show 2*3 ≤ 7 by decide))
        (Nat.le_mul_of_pos_left _ (by omega))
    · rw [max_eq_left hl]
      exact ha.trans (le_of_eq (by ring))
  have hu : d*L ≤ 24*M := by
    have hdiv : d*(A/d) ≤ A := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have hd2 : d ≤ d^2 := by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 2 by decide)
    have hm1 : A ≤ M := le_max_left _ _
    have hm2 : d^2 ≤ M := le_max_right _ _
    dsimp [L]
    nlinarith only [hdiv, hd2, hm1, hm2]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d^3 by positivity)
  calc
    d^3 * L^3 = (d*L)^3 := by ring
    _ ≤ (24*M)^3 := Nat.pow_le_pow_left hu _
    _ = 24^3*M^3 := mul_pow _ _ _
    _ ≤ 24^3*(128*K*d^7) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

private lemma scarcity_arithmetic {d K M L B : ℕ} (hd : 0 < d) (hl : 0 < L)
    (hm : L^3 ≤ M*d^4) (hb : B^3 ≤ K*L^7) (ht : d^2*L ≤ 4*B) :
    d^2 ≤ (64*K)^3 * M^4 := by
  have hf : d^6 ≤ 64*K*L^4 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
    calc
      d^6 * L^3 = (d^2*L)^3 := by ring
      _ ≤ (4*B)^3 := Nat.pow_le_pow_left ht _
      _ = 64*B^3 := by ring
      _ ≤ 64*(K*L^7) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^16 by positivity)
  calc
    d^2 * d^16 = (d^6)^3 := by ring
    _ ≤ (64*K*L^4)^3 := Nat.pow_le_pow_left hf _
    _ = (64*K)^3 * (L^3)^4 := by ring
    _ ≤ (64*K)^3 * (M*d^4)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by ring

/-- A quantitative obstruction to concentrating a prefix on multiples of a large modulus. -/
theorem ASeq.scarce (h : ASeq a) (ha : Mild a) :
    ∀ᶠ d : ℕ in atTop, d < misses a d (d^2) := by
  obtain ⟨K, hK, he⟩ := ha
  let M := 24^3*128*K
  filter_upwards [eventually_gt_atTop ((64*K)^3 * M^4), eventually_gt_atTop M,
      eventually_gt_atTop 2] with d hbound hdm hd
  have hd0 : 0 < d := by omega
  have hd2 : d ≤ d^2 := by simpa using Nat.pow_le_pow_right hd0 (show 1 ≤ 2 by decide)
  obtain ⟨L, h8, hA, hL⟩ := pick_length hK hd0
    (Mild.prefix he (show 0 < 2*d by omega))
  change L^3 ≤ M*d^4 at hL
  have hl : L ≤ d^2 := by
    by_contra! hgt
    have h1 := Nat.pow_le_pow_left hgt.le 3
    have h2 := Nat.mul_lt_mul_of_pos_right (hdm.trans_le hd2) (show 0 < d^4 by positivity)
    nlinarith only [h1, h2, hL]
  by_contra! hmiss
  have hmr := (misses_mono a d (show 2*d ≤ d^2 by omega)).trans hmiss
  have hmn := (misses_mono a d hl).trans hmiss
  have hr : d ≤ 2*d - misses a d (2*d) := by omega
  have hn : L ≤ 2*(L - misses a d L - 2*d) := by omega
  have hcrowd := h.crowd hd0 (2*d) L
  have htop : d^2*L ≤ 4 * a (L-1) := by
    have hstep : d^2*L ≤ 2 * (2*d * a (2*d-1) + a (L-1)) := by
      calc
        _ ≤ d^2*(2*(L - misses a d L - 2*d)) := Nat.mul_le_mul_left _ hn
        _ = 2*(d*(d*(L - misses a d L - 2*d))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left d
          (Nat.mul_le_mul_right _ hr)).trans hcrowd)
    nlinarith only [hstep, Nat.mul_le_mul_left d hA]
  have := scarcity_arithmetic hd0 (by omega) hL (Mild.prefix he (by omega)) htop
  omega

end AGrowth
end
end


/-! ## Cover -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ}

private lemma force_growth {K : ℕ} (he : ∀ n, a n ^ 3 ≤ K * (n+1)^7)
    (h : ASeq a) {B u : ℕ} (hb : 0 < B) (hu : 0 < u)
    (hu' : 64 * K * (2*B)^7 ≤ u) :
    B * u^4 ≤ a (u^3 - 1) := by
  let r := 2*B*u
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : 4*a (r-1) ≤ u^3 := by
    by_contra! hn
    have hl : (4*a (r-1))^3 ≤ (u^3)^3 := by
      calc
        (4*a (r-1))^3 = 64*a (r-1)^3 := by ring
        _ ≤ 64*(K*r^7) := Nat.mul_le_mul_left _ (Mild.prefix he hr)
        _ = (64*K*(2*B)^7)*u^7 := by dsimp [r]; ring
        _ ≤ u^2*u^7 := Nat.mul_le_mul_right _
          (hu'.trans (by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 2 by decide)))
        _ = _ := by ring
    exact (not_lt.mpr hl) (Nat.pow_lt_pow_left hn (by decide))
  have hrr : r ≤ a (r-1) := by simpa [Nat.sub_add_cancel hr] using h.index (r-1)
  have hrel : u^3 ≤ 2*(u^3-r-a (r-1)) := by omega
  have hc := h.translate_bound r (u^3)
  have hupr : r * (u^3 - r - a (r-1)) ≤ a (u^3-1) := by rw [Nat.mul_sub]; omega
  calc
    B * u^4 = B*u * u^3 := by ring
    _ ≤ B*u * (2*(u^3-r-a (r-1))) := Nat.mul_le_mul_left _ hrel
    _ = r * (u^3 - r - a (r-1)) := by dsimp [r]; ring
    _ ≤ _ := hupr

private lemma bracket {N n : ℕ} (hn : 2*N^3 ≤ n) :
    ∃ u ≥ N, 2*u^3 ≤ n ∧ n < 2*(u+1)^3 := by
  let s : Finset ℕ := (range (n+1)).filter (fun u => 2*u^3 ≤ n)
  have hu : ∀ i : ℕ, i ≤ i^3 := by
    intro i
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simpa using Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show 1 ≤ 3 by decide)
  have hi : ∀ u, u ∈ s ↔ 2*u^3 ≤ n := by
    intro u
    simp only [s, mem_filter, mem_range]
    have := hu u
    omega
  let hne : s.Nonempty := ⟨N, (hi N).mpr hn⟩
  let u := s.max' hne
  refine ⟨u, le_max' _ _ ((hi _).mpr hn), (hi u).mp (max'_mem _ hne), ?_⟩
  by_contra! h
  have ht : u+1 ≤ u := le_max' _ _ ((hi _).mpr h)
  omega

/-- Every sufficiently late term lies below the sum of the preceding terms. -/
lemma ASeq.overlap (h : ASeq a) (ha : Mild a) :
    ∀ᶠ n : ℕ in atTop, a n ≤ ∑ i ∈ range n, a i := by
  obtain ⟨K, hk, he⟩ := ha
  let B := K * 16^3
  have hb : 0 < B := by unfold B; positivity
  let N := 64*K*(2*B)^7
  filter_upwards [eventually_ge_atTop (2*N^3)] with n hn
  obtain ⟨u, hu, hlo, hhi⟩ := bracket hn
  have hu0 : 0 < u := lt_of_lt_of_le (by unfold N; positivity) hu
  have hbase := force_growth he h hb hu0 hu
  have hbnd : n+1 ≤ 16*u^3 := by
    have hm := Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (show u+1 ≤ 2*u by omega) 3)
    nlinarith only [hhi, hm]
  have hx : a n ≤ B*u^7 := by
    by_contra! hn'
    have hy : (a n)^3 ≤ (B*u^7)^3 := by
      calc
        _ ≤ K*(n+1)^7 := he n
        _ ≤ K*(16*u^3)^7 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hbnd 7)
        _ = K*16^7*u^21 := by ring
        _ ≤ K^3*16^9*u^21 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide))
          (by decide))
        _ = (B*u^7)^3 := by unfold B; ring
    exact (not_lt.mpr hy) (Nat.pow_lt_pow_left hn' (by decide))
  let s := Finset.Ico (u^3) (2*u^3)
  have hs : s ⊆ range n := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 hlo)
  calc
    a n ≤ B*u^7 := hx
    _ = ∑ _i ∈ s, B*u^4 := by
      have hc : s.card = u^3 := by dsimp [s]; rw [Nat.card_Ico]; omega
      simp only [sum_const, hc]
      change B*u^7 = u^3 * (B*u^4)
      ring
    _ ≤ ∑ i ∈ s, a i := by
      apply sum_le_sum
      intro i hi
      exact hbase.trans (h.1.monotone (by have := (mem_Ico.mp hi).1; omega))
    _ ≤ _ := sum_le_sum_of_subset hs

end AGrowth
end
end


/-! ## Phase -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

def err (θ : ℝ) (x : ℕ) := θ * x - (round (θ * x) : ℝ)
def phase (θ : ℝ) (x : ℕ) := |err θ x|

lemma phase_nonneg (θ : ℝ) (x : ℕ) : 0 ≤ phase θ x := abs_nonneg _

/-- A least denominator at its own error level. -/
def Best (θ : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  0 < q ∧ ∀ (m : ℕ), 0 < m → ∀ z : ℤ,
    |θ * m - z| ≤ |θ * q - p| → q ≤ m

def Fits (θ : ℝ) (N T q : ℕ) : Prop :=
  ∃ p : ℤ, Best θ q p ∧ q ≤ 8*T ∧ 8 * ((N:ℝ) * T) * |θ * q - p| ≤ 1

variable {θ : ℝ} {p : ℤ} {q : ℕ}

lemma Best.le_of_cross (hb : Best θ q p) {m : ℕ} (hm : 0 < m)
    (z : ℤ) (hz : (q:ℤ) * z = (m:ℤ) * p) : q ≤ m := by
  by_contra! hlt
  have hq : (0:ℝ) < q := by exact_mod_cast hb.1
  have hm' : (m:ℝ) < q := by exact_mod_cast hlt
  have hz' : (q:ℝ)*z = (m:ℝ)*p := by exact_mod_cast hz
  have he : (q:ℝ) * (θ * m - z) = (m:ℝ) * (θ * q - p) := by
    linear_combination -hz'
  have hu := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (by positivity : (0:ℝ) < m)] at hu
  exact hlt.not_ge (hb.2 m hm z (le_of_mul_le_mul_left
    (hu.le.trans (mul_le_mul_of_nonneg_right hm'.le (abs_nonneg _))) hq))

lemma Best.dvd_of_cross (hb : Best θ q p) {m : ℕ}
    (z : ℤ) (hz : (q:ℤ)*z = (m:ℤ)*p) : q ∣ m := by
  induction m using Nat.strong_induction_on generalizing z with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact dvd_zero _
    have hqm := hb.le_of_cross (Nat.pos_of_ne_zero hm) z hz
    have hdiv := ih (m-q) (Nat.sub_lt (Nat.pos_of_ne_zero hm) hb.1) (z-p) (by
      rw [Nat.cast_sub hqm]
      linear_combination hz)
    simpa [Nat.sub_add_cancel hqm] using dvd_add hdiv (dvd_refl q)

/-- A short determinant is zero. -/
lemma cross_of_small {m : ℕ} {z : ℤ}
    (h : (q:ℝ)*|θ*m-z| + (m:ℝ)*|θ*q-p| < 1) :
    (q:ℤ)*z = (m:ℤ)*p := by
  let D := (q:ℤ)*z - (m:ℤ)*p
  have hid : (D:ℝ) = (m:ℝ)*(θ*q-p) - (q:ℝ)*(θ*m-z) := by
    dsimp [D]
    push_cast
    ring
  have habs : |(D:ℝ)| < 1 := by
    rw [hid]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [abs_mul (m:ℝ), abs_mul (q:ℝ), Nat.abs_cast, Nat.abs_cast, add_comm]
    exact h
  have hi : |D| < 1 := by exact_mod_cast habs
  have : D = 0 := by have := abs_lt.mp hi; omega
  exact sub_eq_zero.mp this

lemma Best.phase_lb (hb : Best θ q p) {m : ℕ}
    (h : 8*(m:ℝ)*|θ*q-p| ≤ 1) (hnd : ¬ q ∣ m) :
    1 ≤ 2*(q:ℝ)*phase θ m := by
  by_contra! ht
  unfold phase err at ht
  exact hnd (hb.dvd_of_cross (round (θ*m)) (cross_of_small (θ := θ) (by linarith)))

/-- Telescoping a potential on any increasing finite selection. -/
lemma span_le (s : Finset ℕ) (f : ℕ → ℝ) {δ l b : ℝ}
    (hd : 0 ≤ δ) (hl : l ≤ b)
    (h : ∀ i ∈ s, l ≤ f i ∧ f i ≤ b)
    (hstep : ∀ i ∈ s, ∀ j ∈ s, i < j → δ ≤ f j - f i) :
    (s.card:ℝ)*δ ≤ b-l+δ := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [card_empty, Nat.cast_zero, zero_mul]; linarith
    let i := s.max' hs
    have hi : i ∈ s := max'_mem _ hs
    have hcard : (s.card:ℝ) = ((s.erase i).card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    by_cases ht : (s.erase i).Nonempty
    · obtain ⟨j, hj⟩ := ht
      have hj' := (mem_erase.mp hj).2
      have hprev : ∀ k ∈ s.erase i, f k ≤ f i - δ := by
        intro k hk
        linarith [hstep k (mem_erase.mp hk).2 i hi (lt_max'_of_mem_erase_max' s hs hk)]
      have haux := ih (s.erase i) (erase_ssubset hi)
        ((h j hj').1.trans (hprev j hj))
        (fun k hk => ⟨(h k (mem_erase.mp hk).2).1, hprev k hk⟩)
        (fun k hk v hv => hstep k (mem_erase.mp hk).2 v (mem_erase.mp hv).2)
      rw [hcard]
      linarith [(h i hi).2]
    · rw [hcard, not_nonempty_iff_eq_empty.mp ht]
      simp only [card_empty, Nat.cast_zero, zero_add, one_mul]
      linarith

end AGrowth
end
end


/-! ## Window -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {θ t : ℝ} {a : ℕ → ℕ} {p : ℤ} {q : ℕ}

/-- A good difference is an admissible denominator. -/
lemma error_diff (θ : ℝ) {x y : ℕ} (hxy : x ≤ y) :
    θ * ((y-x:ℕ):ℝ) - ((round (θ*y) - round (θ*x) : ℤ):ℝ) =
      err θ y - err θ x := by
  rw [Nat.cast_sub hxy, Int.cast_sub]
  unfold err
  ring

lemma diff_le {x y : ℕ} (hx : phase θ x ≤ t) (hy : phase θ y ≤ t) :
    |err θ y - err θ x| ≤ 2*t := by
  unfold phase at hx hy
  exact (abs_sub _ _).trans (by linarith)

lemma signed_unit (x : ℝ) : ∃ u : ℝ, |u| = 1 ∧ u*x = |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩

/-- The correction for large jumps is proportional to their total length. -/
lemma jump {x y : ℕ} (hxy : x < y)
    (hx : phase θ x ≤ t) (hy : phase θ y ≤ t)
    (ht : 0 ≤ t) (hqt : (q:ℝ) * (2*t) < 1/2)
    (hq : 0 < q) (hqm : q ≤ y-x)
    (hδ : |θ*q-p| ≤ 2*t) {u : ℝ} (hu : |u| = 1) (hs : u*(θ*q-p) = |θ*q-p|) :
    |θ*q-p| ≤ u * (err θ y - err θ x) + 8*t*|θ*q-p| * ((y:ℝ)-x) := by
  let m := y-x
  let z := round (θ*y) - round (θ*x)
  have hm : (m:ℝ) = (y:ℝ)-x := Nat.cast_sub hxy.le
  have hz : θ * (m:ℝ) - (z:ℝ) = err θ y - err θ x := error_diff θ hxy.le
  have hdiff := diff_le hx hy
  rw [← hm]
  rcases lt_or_ge ((m:ℝ)*|θ*q-p|) (1/2) with hsmall | hlarge
  · have hcross : (q:ℤ)*z = (m:ℤ)*p := by
      apply cross_of_small (θ := θ)
      rw [hz]
      linarith [mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg q)]
    have hc : (q:ℝ)*z = (m:ℝ)*p := by exact_mod_cast hcross
    have hid : (q:ℝ) * (u * (err θ y - err θ x)) = (m:ℝ)*|θ*q-p| := by
      rw [← hz, ← hs]
      linear_combination -u*hc
    have hqm' : (q:ℝ) ≤ m := by exact_mod_cast hqm
    have hl : |θ*q-p| ≤ u * (err θ y - err θ x) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
      rw [hid]
      exact mul_le_mul_of_nonneg_right hqm' (abs_nonneg _)
    exact hl.trans (le_add_of_nonneg_right (by positivity))
  · have hu' : |u * (err θ y - err θ x)| ≤ 2*t := by
      rw [abs_mul, hu, one_mul]
      exact hdiff
    linarith [(abs_le.mp hu').1, mul_le_mul_of_nonneg_left hlarge ht]

lemma close_pair {s : Finset ℕ} {N T : ℕ}
    (hn : 16 ≤ N) (ht : 0 < T) (hc : N ≤ 4*s.card)
    (hs : ∀ i ∈ s, a i ≤ N*T) (ha : StrictMono a) :
    ∃ i ∈ s, ∃ j ∈ s, a i < a j ∧ a j - a i ≤ 8*T := by
  by_contra! h
  have hb := span_le s (fun i => (a i : ℝ)) (δ := 8*(T:ℝ)) (l := 0) (b := (N:ℝ)*T)
    (by positivity) (by positivity) (fun i hi => ⟨by positivity, by exact_mod_cast hs i hi⟩)
    (by
      intro i hi j hj hij
      have hgap := h i hi j hj (ha hij)
      have : a i + 8*T ≤ a j := by omega
      have h' : (a i:ℝ) + 8*T ≤ a j := by exact_mod_cast this
      linarith)
  have hh : (N:ℝ) ≤ 4*(s.card:ℝ) := by exact_mod_cast hc
  have hl : (16:ℝ) ≤ N := by exact_mod_cast hn
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_right hh ht'.le, mul_le_mul_of_nonneg_right hl ht'.le]



private lemma telescope_cost {N T k t δ : ℝ} (hn : 16 ≤ N) (ht : 0 < T)
    (hs : 1000*T*t = 1) (hd : 0 ≤ δ) (hk : N ≤ 4*k)
    (hb : k*δ ≤ t + 8*t*δ*(N*T) - (-t) + δ) :
    8*(N*T)*δ ≤ 1 := by
  have hnδ := mul_le_mul_of_nonneg_right hn hd
  have hkδ := mul_le_mul_of_nonneg_right hk hd
  have hs' := congrArg (fun x : ℝ => x*(N*δ)) hs
  have h0 : N*δ ≤ 16*t := by linarith
  linarith [mul_le_mul_of_nonneg_right h0 ht.le]

lemma window {s : Finset ℕ} {N T : ℕ}
    (hn : 16 ≤ N) (ht : 0 < T) (hc : N ≤ 4*s.card)
    (hs : ∀ i ∈ s, a i ≤ N*T) (ha : StrictMono a)
    (ht0 : 0 ≤ t) (ht1 : 1000*(T:ℝ)*t = 1)
    (he : ∀ i ∈ s, phase θ (a i) ≤ t) :
    ∃ q : ℕ, Fits θ N T q := by
  classical
  let R : ℕ → Prop := fun q => 0 < q ∧ ∃ p : ℤ, |θ*q-p| ≤ 2*t
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i < j → R (a j - a i) := by
    intro i hi j hj hij
    refine ⟨Nat.sub_pos_of_lt (ha hij), round (θ*a j) - round (θ*a i), ?_⟩
    rw [error_diff θ (ha hij).le]
    exact diff_le (he i hi) (he j hj)
  obtain ⟨i, hi, j, hj, hij, hgap⟩ := close_pair hn ht hc hs ha
  have hh : ∃ q, R q := ⟨_, hpair i hi j hj (ha.lt_iff_lt.mp hij)⟩
  let q := Nat.find hh
  obtain ⟨hq, p, hp⟩ := show R q from Nat.find_spec hh
  have hq8 : q ≤ 8*T := (Nat.find_min' hh (hpair i hi j hj (ha.lt_iff_lt.mp hij))).trans hgap
  have hbest : Best θ q p :=
    ⟨hq, fun m hm z hz => Nat.find_min' hh (show R m from ⟨hm, z, hz.trans hp⟩)⟩
  refine ⟨q, p, hbest, hq8, ?_⟩
  have hqt : (q:ℝ)*(2*t) < 1/2 := by
    have hl : (q:ℝ) ≤ 8*T := by exact_mod_cast hq8
    linarith [mul_le_mul_of_nonneg_right hl ht0]
  obtain ⟨u, hu, hr⟩ := signed_unit (θ*q-p)
  let δ := |θ*q-p|
  have hd : 0 ≤ δ := abs_nonneg _
  let f : ℕ → ℝ := fun v => u * err θ (a v) + 8*t*δ*a v
  refine telescope_cost (k := s.card) (by exact_mod_cast hn) (by positivity)
    ht1 hd (by exact_mod_cast hc) ?_
  refine span_le s f hd (by linarith [show 0 ≤ 8*t*δ*((N:ℝ)*T) by positivity]) ?_ ?_
  · intro v hv
    have hl : |u*err θ (a v)| ≤ t := by
      rw [abs_mul, hu, one_mul]
      exact he v hv
    have hx : (a v:ℝ) ≤ (N:ℝ)*T := by exact_mod_cast hs v hv
    exact ⟨(abs_le.mp hl).1.trans (le_add_of_nonneg_right (by positivity)),
      add_le_add (abs_le.mp hl).2 (mul_le_mul_of_nonneg_left hx (by positivity))⟩
  · intro v hv w hw hvw
    have hmin : q ≤ a w - a v := Nat.find_min' hh (hpair v hv w hw hvw)
    have hstep := jump (ha hvw) (he v hv) (he w hw) ht0 hqt hq hmin hp hu hr
    dsimp [f, δ]
    linarith only [hstep]



/-- The harmonic cost here is measured on indices, without any gap bound. -/
def bill (a : ℕ → ℕ) (θ : ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.Ico (N/2) N, phase θ (a i)

lemma bill_nonneg (a : ℕ → ℕ) (θ : ℝ) (N : ℕ) : 0 ≤ bill a θ N :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma fit_of_cheap {N G : ℕ} (hn : 16 ≤ N) (hg : 0 < G)
    (ha : StrictMono a) (hbd : ∀ i < N, a i ≤ N*(N*G))
    (hcost : 4000*(G:ℝ)*bill a θ N < 1) :
    ∃ q, Fits θ N (N*G) q := by
  classical
  let s := Finset.Ico (N/2) N
  let t := 1 / (1000*((N:ℝ)*G))
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : 1000*((N*G:ℕ):ℝ)*t = 1 := by
    dsimp [t]
    push_cast
    field_simp
  let good := fun i => phase θ (a i) ≤ t
  have hc : N ≤ 4*(s.filter good).card := by
    by_contra! hl
    let b := s.filter (fun i => ¬good i)
    have hbad : N ≤ 4*b.card := by
      have he : (s.filter good).card + b.card = N - N/2 := by
        rw [← Nat.card_Ico]
        exact card_filter_add_card_filter_not _
      omega
    have hcst : (b.card:ℝ)*t ≤ bill a θ N := by
      calc
        _ = ∑ _i ∈ b, t := by simp
        _ ≤ ∑ i ∈ b, phase θ (a i) := sum_le_sum fun i hi =>
          le_of_not_ge (mem_filter.mp hi).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    have hnb : (N:ℝ) ≤ 4*b.card := by exact_mod_cast hbad
    have hnbt := mul_le_mul_of_nonneg_right hnb ht0
    push_cast at ht1
    linarith only [ht1, hcost,
      mul_le_mul_of_nonneg_left hnbt (Nat.cast_nonneg G : (0:ℝ) ≤ G),
      mul_le_mul_of_nonneg_left hcst (Nat.cast_nonneg G : (0:ℝ) ≤ G)]
  exact window hn (by positivity) hc
    (fun i hi => hbd i (mem_Ico.mp (mem_filter.mp hi).1).2)
    ha ht0 ht1 (fun _ hi => (mem_filter.mp hi).2)

/-- Consecutive accurate windows overlap in a common primitive denominator. -/
lemma Fits.equal {N M T U q r : ℕ} (h : Fits θ N T q) (h' : Fits θ M U r)
    (hr : r ≤ N*T) (hq : q ≤ M*U) : q = r := by
  obtain ⟨p, hp, _, he⟩ := h
  obtain ⟨z, hz, _, he'⟩ := h'
  have hr' : (r:ℝ) ≤ (N:ℝ)*T := by exact_mod_cast hr
  have hq' : (q:ℝ) ≤ (M:ℝ)*U := by exact_mod_cast hq
  have hcross : (q:ℤ)*z = (r:ℤ)*p := cross_of_small (θ := θ) (by
    linarith only [he, he', mul_le_mul_of_nonneg_right hr' (abs_nonneg (θ*q-p)),
      mul_le_mul_of_nonneg_right hq' (abs_nonneg (θ*r-z))])
  exact Nat.le_antisymm (hp.le_of_cross hz.1 z hcross) (hz.le_of_cross hp.1 p hcross.symm)

end AGrowth
end
end


/-! ## Obstruction -/

section
open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {θ : ℝ} {a : ℕ → ℕ}

def Aperiodic (θ : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ z : ℤ, θ*q ≠ (z:ℝ)

lemma Aperiodic.large (hi : Aperiodic θ) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ T q : ℕ, 0 < T → Fits θ N T q → b ≤ q := by
  have hlarge : ∀ᶠ N : ℕ in atTop, ∀ q ∈ range b, 0 < q → 1 < (N:ℝ)*phase θ q := by
    rw [eventually_all_finset]
    intro q hq
    by_cases h : 0 < q
    · have hp : 0 < phase θ q := abs_pos.mpr (sub_ne_zero.mpr (hi q h (round (θ*q))))
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / phase θ q)
      filter_upwards [eventually_ge_atTop m] with n hn _
      exact (div_lt_iff₀ hp).mp (hm.trans_le (by exact_mod_cast hn))
    · exact Eventually.of_forall fun _ ht => False.elim (h ht)
  filter_upwards [hlarge] with N hN T q ht hf
  obtain ⟨p, hp, _, he⟩ := hf
  by_contra! hq
  have hx := hN q (mem_range.mpr hq) hp.1
  have hr : phase θ q ≤ |θ*q-p| := round_le _ _
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hmul : (N:ℝ)*phase θ q ≤ 8*((N:ℝ)*T)*|θ*q-p| := by
    exact mul_le_mul (by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]) hr
      (phase_nonneg _ _) (by positivity)
  exact hx.not_ge (hmul.trans he)

lemma nonmultiples_small {u : Finset ℕ}
    (hu : ∀ i ∈ u, phase θ (a i) ≥ 0)
    (h1 : ∑ i ∈ u, phase θ (a i) < 1/8)
    {v : Finset ℕ} (hv : v ⊆ u) {q : ℕ}
    (h2 : ∀ i ∈ v, 1 ≤ 2*(q:ℝ)*phase θ (a i)) :
    2*v.card ≤ q := by
  have hc : (v.card:ℝ) ≤ 2*(q:ℝ)*(∑ i ∈ u, phase θ (a i)) := by
    calc
      _ = ∑ _i ∈ v, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ v, 2*(q:ℝ)*phase θ (a i) := sum_le_sum h2
      _ = 2*(q:ℝ)*(∑ i ∈ v, phase θ (a i)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hv (fun i hi _ => hu i hi)) (by positivity)
  have hle : 2*(v.card:ℝ) ≤ q := by
    linarith [mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  exact_mod_cast hle

/-- Once N is large, an accurate fit cannot have q² ≤ N. -/
theorem no_small_fit (ha : ASeq a) (hc : Mild a) (hi : Aperiodic θ)
    (hs : Summable (fun i => phase θ (a i))) :
    ∀ᶠ N : ℕ in atTop, ∀ T q : ℕ, 0 < T → (∀ i < N, a i ≤ N*T) →
      Fits θ N T q → N < q^2 := by
  classical
  obtain ⟨s, ht⟩ := summable_iff_vanishing_norm.mp hs (1/8) (by norm_num)
  obtain ⟨d, hd⟩ := eventually_atTop.1 (ha.scarce hc)
  filter_upwards [hi.large (d + 2*s.card)] with N hN T q hT hbd hfit
  have hq := hN T q hT hfit
  obtain ⟨p, hp, _, he⟩ := hfit
  by_contra! hq2
  let u := range (q^2) \ s
  let w := (range (q^2)).filter (fun i => ¬ q ∣ a i)
  let v := w \ s
  have hsmall : ∑ i ∈ u, phase θ (a i) < 1/8 := by
    have h := ht u (Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2)
    rw [Real.norm_eq_abs] at h
    exact (abs_lt.mp h).2
  have hv : v ⊆ u := by
    intro i hi
    obtain ⟨hw, hs⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hs⟩
  have hsize : 2*v.card ≤ q := by
    apply nonmultiples_small (fun _ _ => phase_nonneg _ _) hsmall hv
    intro i hiv
    obtain ⟨hir, hnd⟩ := mem_filter.mp (Finset.mem_sdiff.mp hiv).1
    have hiN := lt_of_lt_of_le (mem_range.mp hir) hq2
    have hi' : (a i:ℝ) ≤ (N:ℝ)*T := by exact_mod_cast hbd i hiN
    refine hp.phase_lb ?_ hnd
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 8))
      (abs_nonneg _)).trans he
  have hw : w.card ≤ v.card + s.card := card_le_card_sdiff_add_card
  have hm : q < w.card := hd q (by omega)
  omega

end AGrowth
end
end


/-! ## Scales -/

section
open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {θ : ℝ} {a G : ℕ → ℕ}

/-- Bounds on the multiplicative factor in a quadratic majorant. -/
def Rate (G : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → 0 < G n) ∧ ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n → (G n)^3 ≤ K*n

def Major (a G : ℕ → ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ i < N, a i ≤ N*(N*G N)

lemma Major.mild (hm : Major a G) (hg : Rate G) : Mild a := by
  obtain ⟨K, hK, hrate⟩ := hg.2
  refine ⟨K,hK,fun n => ?_⟩
  calc
    _ ≤ ((n+1)*((n+1)*G (n+1)))^3 := Nat.pow_le_pow_left (hm _ (by omega) n (by omega)) _
    _ = (n+1)^6 * (G (n+1))^3 := by ring
    _ ≤ (n+1)^6 * (K*(n+1)) := Nat.mul_le_mul_left _ (hrate (n+1) (by omega))
    _ = _ := by ring

private def Size (t i : ℕ) := t^(3*i)
private def Width (G : ℕ → ℕ) (t i : ℕ) := Size t i * G (Size t i)

private lemma size_min {t i : ℕ} (ht : 0 < t) (hi : 1 ≤ i) : t ≤ Size t i := by
  simpa [Size] using Nat.pow_le_pow_right ht (show 1 ≤ 3*i by omega)

private lemma product_min {t i : ℕ} (ht : 0 < t) (hg : Rate G) :
    t^(6*i) ≤ Size t i * Width G t i := by
  have hs : 0 < Size t i := by unfold Size; positivity
  calc
    t^(6*i) = Size t i * Size t i := by
      unfold Size
      rw [← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (hg.1 _ hs))

private lemma size_fit {K t i q : ℕ}
    (hk : 0 < K) (hK : ∀ n : ℕ, 0 < n → (G n)^3 ≤ K*n)
    (ht : 0 < t) (htK : 8*K ≤ t)
    (hf : Fits θ (Size t i) (Width G t i) q) :
    q ≤ t^(4*i+1) := by
  obtain ⟨_, _, hq, _⟩ := hf
  have hG : G (Size t i) ≤ K*t^i := by
    have he : G (Size t i)^3 ≤ (K*t^i)^3 := by
      calc
        _ ≤ K * Size t i := hK _ (by unfold Size; positivity)
        _ ≤ K^3 * Size t i :=
          Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide))
        _ = _ := by unfold Size; rw [mul_pow, ← pow_mul, mul_comm i 3]
    by_contra! hl
    exact he.not_gt (Nat.pow_lt_pow_left hl (by decide))
  calc
    q ≤ 8*Width G t i := hq
    _ ≤ 8*(Size t i * (K*t^i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hG)
    _ = 8*K * t^(4*i) := by
      unfold Size
      rw [show 4*i = 3*i+i by omega, pow_add]
      ring
    _ ≤ t * t^(4*i) := Nat.mul_le_mul_right _ htK
    _ = _ := by rw [pow_succ, mul_comm]

private lemma lock {K t : ℕ} (hk : 0 < K) (hK : ∀ n : ℕ, 0 < n → (G n)^3 ≤ K*n)
    (ht : 0 < t) (htK : 8*K ≤ t) (hg : Rate G)
    (hall : ∀ i ∈ Icc 3 10, ∃ q, Fits θ (Size t i) (Width G t i) q) :
    ∃ q, Fits θ (Size t 10) (Width G t 10) q ∧ q^2 ≤ Size t 10 := by
  obtain ⟨q, hq⟩ := hall 3 (by decide)
  have hinit : q ≤ t^13 := size_fit hk hK ht htK hq
  have hevery : ∀ i : ℕ, 3 ≤ i → i ≤ 10 → Fits θ (Size t i) (Width G t i) q := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => hq
    | succ i hai ih =>
      intro hb
      obtain ⟨r, hr⟩ := hall (i+1) (mem_Icc.mpr (by omega))
      have hprev := ih (by omega)
      have hfr := size_fit hk hK ht htK hr
      have hfq := size_fit hk hK ht htK hprev
      have hqr : q = r := hprev.equal hr
        (hfr.trans ((Nat.pow_le_pow_right ht (by omega)).trans (product_min ht hg)))
        (hfq.trans ((Nat.pow_le_pow_right ht (by omega)).trans (product_min ht hg)))
      exact hqr.symm ▸ hr
  refine ⟨q, hevery 10 (by decide) (by decide), ?_⟩
  calc
    q^2 ≤ (t^13)^2 := Nat.pow_le_pow_left hinit _
    _ = t^26 := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right ht (show 26 ≤ 3*10 by decide)

theorem some_expensive (ha : ASeq a) (hg : Rate G) (hm : Major a G) (hi : Aperiodic θ)
    (hs : Summable (fun i => phase θ (a i))) :
    ∀ᶠ t : ℕ in atTop, ∃ i ∈ Icc 3 10,
      1 ≤ 4000*(G (t^(3*i)):ℝ)*bill a θ (t^(3*i)) := by
  obtain ⟨K, hk, hK⟩ := hg.2
  obtain ⟨D, hd⟩ := eventually_atTop.1 (no_small_fit ha (hm.mild hg) hi hs)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 16, eventually_ge_atTop (8*K)]
    with t ht ht16 htK
  have ht0 : 0 < t := by omega
  by_contra! hn
  have hall : ∀ i ∈ Icc 3 10, ∃ q, Fits θ (Size t i) (Width G t i) q := by
    intro i h
    have hl := size_min ht0 (show 1 ≤ i by have := mem_Icc.mp h; omega)
    have hs' : 0 < Size t i := ht0.trans_le hl
    exact fit_of_cheap (ht16.trans hl) (hg.1 _ hs') ha.1 (hm _ hs') (hn i h)
  obtain ⟨q, hfit, hsq⟩ := lock hk hK ht0 htK hg hall
  have hl := size_min ht0 (show 1 ≤ 10 by decide)
  have hsp := ht0.trans_le hl
  have hwp : 0 < Width G t 10 := Nat.mul_pos hsp (hg.1 _ hsp)
  exact (hd _ (ht.trans hl) _ _ hwp (hm _ hsp) hfit).not_ge hsq

end AGrowth
end
end


/-! ## Series -/

section
open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {θ : ℝ} {a G : ℕ → ℕ}

def Cost (G : ℕ → ℕ) : Prop :=
  Summable (fun j : ℕ => 1 / (G (2^j) : ℝ))

lemma rate_pos (hr : Rate G) (j : ℕ) : 0 < (G (2^j):ℝ) := by
  exact_mod_cast hr.1 _ (by positivity)

lemma cost_anti (hr : Rate G) (hG : Monotone G) :
    Antitone (fun j : ℕ => 1/(G (2^j):ℝ)) := by
  intro j k hjk
  exact one_div_le_one_div_of_le (rate_pos hr j)
    (by exact_mod_cast hG (Nat.pow_le_pow_right (by decide : 0 < 2) hjk))

lemma summable_bills (hs : Summable (fun i => phase θ (a i))) (k : ℕ) (hk : 0 < k) :
    Summable (fun j : ℕ => bill a θ ((2^j)^k)) := by
  let L := fun j : ℕ => (2^j)^k
  let B := fun j : ℕ => Finset.Ico (L j / 2) (L j)
  have hpair : ∀ i j, i < j → Disjoint (B i) (B j) := by
    intro i j hij
    have hsep : L i ≤ L j / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      dsimp [L]
      rw [← pow_mul, ← pow_mul, ← pow_succ]
      refine Nat.pow_le_pow_right (by decide) ?_
      have := Nat.mul_le_mul_right k hij
      rw [Nat.succ_mul] at this
      omega
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt.mpr (hsep.trans (mem_Ico.mp hy).1)) (mem_Ico.mp hx).2
  apply summable_of_sum_le (c := ∑' i, phase θ (a i)) (fun _ => bill_nonneg _ _ _)
  intro s
  have hp : (↑s : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair i j h
    · exact (hpair j i h).symm
  change (∑ j ∈ s, ∑ i ∈ B j, phase θ (a i)) ≤ _
  rw [← sum_biUnion hp]
  exact hs.sum_le_tsum _ (fun _ _ => phase_nonneg _ _)

/-- No spacing condition between consecutive terms is assumed here. -/
theorem cost_of_finite_phase (ha : ASeq a) (hg : Rate G) (hG : Monotone G)
    (hm : Major a G) (hi : Aperiodic θ) (hs : Summable (fun i => phase θ (a i))) :
    Cost G := by
  let f := fun j : ℕ => 1/(G (2^j):ℝ)
  let U := fun i j : ℕ => 4000 * bill a θ ((2^j)^(3*i))
  have hU : Summable (fun j => ∑ i ∈ Icc 3 10, U i j) :=
    summable_sum (f := U) (fun i hi =>
      (summable_bills hs (3*i) (by have := mem_Icc.mp hi; omega)).mul_left _)
  have hstep : Summable (fun j : ℕ => f (30*j + 0)) := by
    apply hU.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    have ht : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    filter_upwards [ht.eventually (some_expensive ha hg hm hi hs)] with j hj
    obtain ⟨i, hi, hcost⟩ := hj
    have hle : (2^j:ℕ)^(3*i) ≤ 2^(30*j+0) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hi' := (mem_Icc.mp hi).2
      nlinarith
    have hG0 : 0 < (G ((2^j)^(3*i)):ℝ) := by exact_mod_cast hg.1 _ (by positivity)
    have hpos : 0 ≤ f (30*j+0) := by unfold f; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc
      _ ≤ 1/(G ((2^j)^(3*i)):ℝ) :=
        one_div_le_one_div_of_le hG0 (by exact_mod_cast hG hle)
      _ ≤ U i j := by
        rw [div_le_iff₀ hG0]
        dsimp [U]
        linarith only [hcost]
      _ ≤ _ := single_le_sum (f := fun r => U r j)
        (fun r _ => mul_nonneg (by norm_num) (bill_nonneg _ _ _)) hi
  exact (summable_indicator_mod_iff (cost_anti hg hG) ((0:ℕ) : ZMod 30)).mp
    ((summable_indicator_mod_iff_summable 30 0 f).mpr hstep)

end AGrowth
end
end


/-! ## Transfer -/

section
open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {a b F : ℕ → ℕ}

def Within (b a : ℕ → ℕ) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ i, b i ≤ a (L*(i+1) - 1)

lemma Within.of_progression {d c r : ℕ} (ha : StrictMono a)
    (he : ∀ i, b i = a (d*i + c) / r) : Within b a := by
  refine ⟨d+c+1, by omega, fun i => ?_⟩
  rw [he]
  exact le_trans (Nat.div_le_self _ _) (ha.monotone (by
    have : d*i+c+1 ≤ (d+c+1)*(i+1) := by nlinarith
    omega))

lemma control (hb : Within b a) (ha : StrictMono a)
    (hg : Grows a F) (hr : Rate F) (hF : Monotone F) :
    ∃ G, Rate G ∧ Monotone G ∧ Major b G ∧ (Cost G → Cost F) := by
  obtain ⟨L, hL, hx⟩ := hb
  obtain ⟨K, hK, hka⟩ := hg
  obtain ⟨D, hD, hd⟩ := hr.2
  let H := K*L^2
  have hH : 0 < H := by unfold H; positivity
  let G := fun n => H*F (L*n)
  have hG : ∀ n, 0 < n → 0 < G n := fun _ hn => Nat.mul_pos hH (hr.1 _ (Nat.mul_pos hL hn))
  refine ⟨G, ⟨hG, H^3 * D * L, by positivity, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn
    rw [show G n = H * F (L*n) by rfl, mul_pow]
    exact le_trans (Nat.mul_le_mul_left _ (hd _ (Nat.mul_pos hL hn))) (le_of_eq (by ring))
  · exact fun i j hij => Nat.mul_le_mul_left _ (hF (Nat.mul_le_mul_left L hij))
  · intro N hn i hi
    calc
      b i ≤ a (L*(i+1)-1) := hx i
      _ ≤ a (L*N-1) := ha.monotone (Nat.sub_le_sub_right (Nat.mul_le_mul_left L hi) 1)
      _ ≤ K * (L*N-1+1)^2 * F (L*N-1+1) := hka _
      _ = N*(N*G N) := by
        rw [Nat.sub_add_cancel (Nat.mul_pos hL hn)]
        dsimp [G,H]
        ring
  intro hcost
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (eventually_ge_atTop L)).exists
  unfold Cost at *
  rw [← summable_nat_add_iff k]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hcost.mul_left (H:ℝ))
  intro j
  have hLj : L*2^j ≤ 2^(j+k) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hk
  have hFj : (0:ℝ) < F (L*2^j) := by exact_mod_cast hr.1 _ (by positivity)
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ 1/(F (L*2^j):ℝ) := one_div_le_one_div_of_le hFj (by exact_mod_cast hF hLj)
    _ = (H:ℝ) * (1/(G (2^j):ℝ)) := by
      dsimp [G]
      push_cast
      field_simp

lemma Within.mild (hb : Within b a) (ha : StrictMono a)
    (hg : Grows a F) (hr : Rate F) (hF : Monotone F) :
    Mild b := by
  obtain ⟨_, hR, _, hM, _⟩ := control hb ha hg hr hF
  exact hM.mild hR

lemma must_diverge (hb : Within b a) (ha : StrictMono a)
    (hg : Grows a F) (hr : Rate F) (hF : Monotone F) (hf : ¬ Cost F) (hs : ASeq b)
    {θ : ℝ} (hθ : Aperiodic θ) :
    ¬ Summable (fun i => phase θ (b i)) := by
  obtain ⟨_, hR, hmo, hM, hback⟩ := control hb ha hg hr hF
  exact fun h => hf (hback (cost_of_finite_phase hs hR hmo hM hθ h))

end AGrowth
end
end


/-! ## Residue -/

section
open Finset
open scoped BigOperators
noncomputable section
namespace AGrowth

def Enough (C : Set ℕ) (d : ℕ) : Prop :=
  ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ C ∧ d ≤ s.card ∧ ∀ x ∈ s, ¬d ∣ x

def Covers (C : Set ℕ) (m : ℕ) : Prop :=
  ∀ n : ℕ, ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ C ∧ (∑ i ∈ s, i) ≡ n [MOD m]

lemma Enough.mono {C D : Set ℕ} {m : ℕ} (h : Enough C m) (hc : C ⊆ D) : Enough D m := by
  obtain ⟨s, hs, hq, hr⟩ := h
  exact ⟨s, hs.trans hc, hq, hr⟩

private def residues (m : ℕ) (u : Finset ℕ) :=
  u.powerset.image (fun v => (∑ i ∈ v, i) % m)

private lemma residues_step {C : Set ℕ} {m x : ℕ} {u : Finset ℕ}
    (hu : (↑u : Set ℕ) ⊆ C) (hx : x ∉ u)
    (he : residues m (insert x u) ⊆ residues m u) (s : Finset ℕ)
    (hs : (↑s : Set ℕ) ⊆ C) :
    ∃ t : Finset ℕ, (↑t : Set ℕ) ⊆ C ∧ (∑ i ∈ t, i) ≡ (∑ i ∈ s, i) + x [MOD m] := by
  let v := s ∩ u
  have hv : v ⊆ u := inter_subset_right
  have hvs : v ⊆ s := inter_subset_left
  have hxu : insert x v ⊆ insert x u := insert_subset_insert x hv
  have hm : (∑ i ∈ insert x v, i) % m ∈ residues m (insert x u) :=
    mem_image.mpr ⟨_, mem_powerset.mpr hxu, rfl⟩
  obtain ⟨w, hw, heq⟩ := mem_image.mp (he hm)
  have hw' := mem_powerset.mp hw
  have hd : Disjoint (s \ u) w :=
    Finset.disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (hw' hj)
  refine ⟨(s \ u) ∪ w, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · exact hs (mem_sdiff.mp h).1
    · exact hu (hw' h)
  have hsplit : (∑ i ∈ s \ u, i) + (∑ i ∈ v, i) = ∑ i ∈ s, i := by
    have heq' : s \ u = s \ v := by ext; simp [v]
    rw [heq']
    exact sum_sdiff hvs
  rw [sum_union hd]
  have hcong : (∑ i ∈ w, i) ≡ (∑ i ∈ insert x v, i) [MOD m] := heq
  refine (hcong.add_left (∑ i ∈ s \ u, i)).trans ?_
  rw [sum_insert (show x ∉ v from fun hvx => hx (hv hvx))]
  exact (by rw [show (∑ i ∈ s \ u, i) + (x + ∑ i ∈ v, i) = (∑ i ∈ s, i) + x by omega])

private lemma reduce_modulus {C : Set ℕ} {m x : ℕ} (hm : 0 < m)
    (hx : ¬m ∣ x) (hc : Covers C (x%m))
    (hstep : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ C →
      ∃ t : Finset ℕ, (↑t : Set ℕ) ⊆ C ∧ (∑ i ∈ t, i) ≡ (∑ i ∈ s, i)+x [MOD m]) :
    Covers C m := by
  let r := x%m
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hx (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hxr : x ≡ r [MOD m] := by simp [Nat.ModEq, r]
  intro n
  obtain ⟨s, hs, hsum⟩ := hc n
  let w := ∑ i ∈ s, i
  have hmove : ∀ k : ℕ, ∃ t : Finset ℕ,
      (↑t : Set ℕ) ⊆ C ∧ (∑ i ∈ t, i) ≡ w + r*k [MOD m] := by
    intro k
    induction k with
    | zero => exact ⟨s, hs, by simp [w, Nat.ModEq]⟩
    | succ k ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨t, ht, ht'⟩ := hstep v hv
      refine ⟨t, ht, ?_⟩
      rw [Nat.mul_succ, ← add_assoc]
      exact ht'.trans (he.add hxr)
  let z := r*(m*w)+n
  have hz : w ≤ z := le_trans (Nat.le_mul_of_pos_left w hm)
    (le_trans (Nat.le_mul_of_pos_left _ hr) (Nat.le_add_right _ _))
  have hz' : w ≡ z [MOD r] := hsum.trans Nat.ModEq.modulus_mul_add.symm
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hz).mp hz'
  obtain ⟨t, ht, he⟩ := hmove k
  refine ⟨t, ht, he.trans ?_⟩
  rw [← hk, Nat.add_sub_cancel' hz]
  unfold z
  rw [mul_left_comm]
  exact Nat.ModEq.modulus_mul_add

/-- At the first uncovered modulus every added nonmultiple must enlarge the
set of attainable residues, even on a finite subcollection. -/
theorem covers_of_enough {C : Set ℕ} (ha : ∀ d ≥ 2, Enough C d) :
    ∀ m, 0 < m → Covers C m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · exact fun n => ⟨∅, by simp, by simp [hm1, Nat.ModEq, Nat.mod_one]⟩
    by_contra hmiss
    have hcount : ∀ u : Finset ℕ, (↑u : Set ℕ) ⊆ C → (∀ x ∈ u, ¬m ∣ x) →
        u.card < (residues m u).card := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp [residues]
      | @insert x u hx ih' =>
        intro hu hx'
        have hu' : (↑u : Set ℕ) ⊆ C := fun i hi => hu (mem_insert.mpr (Or.inr hi))
        have hnd := hx' x (mem_insert_self _ _)
        have hprev := ih' hu' (fun y hy => hx' y (mem_insert.mpr (Or.inr hy)))
        have hlt : residues m u ⊂ residues m (insert x u) := by
          constructor
          · exact image_mono _ (powerset_mono.mpr (subset_insert _ _))
          intro hrev
          have hr0 : 0 < x%m := Nat.pos_of_ne_zero
            (fun h => hnd (Nat.dvd_iff_mod_eq_zero.mpr h))
          exact hmiss (reduce_modulus hm hnd (ih _ (Nat.mod_lt x hm) hr0)
            (residues_step hu' hx hrev))
        rw [card_insert_of_notMem hx]
        exact Nat.lt_of_le_of_lt hprev (card_lt_card hlt)
    obtain ⟨u, hu, hc, hd⟩ := ha m (by omega)
    have hsub : residues m u ⊆ range m := by
      intro z hz
      obtain ⟨v, _, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ hm)
    exact (hcount u hu hd).not_ge ((card_le_card hsub).trans (by simpa using hc))

end AGrowth
end
end


/-! ## Normalize -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {S : Set ℕ}

lemma eventually_enough (h : ASeq a) (hg : Mild a) :
    ∀ᶠ k : ℕ in atTop, Enough (Set.range a) k := by
  filter_upwards [h.scarce hg] with k hk
  let U := (range (k^2)).filter (fun i => ¬ k ∣ a i)
  refine ⟨U.image a, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨i,rfl⟩
  · rw [card_image_of_injective _ h.1.injective]
    exact hk.le
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2

def scaled (a : ℕ → ℕ) (d : ℕ) := {x | d*x ∈ Set.range a}

lemma scaled_free (h : ASeq a) {d : ℕ} (hd : 0 < d) : Free (scaled a d) := by
  intro x hx s hs ht
  have hi : Function.Injective (fun z => d*z) := fun i j heq => Nat.eq_of_mul_eq_mul_left hd heq
  have hh : (↑(s.image (fun z => d*z)) : Set ℕ) ⊆ Set.range a := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact hs hi
  have hy := h.2 (d*x) hx _ hh (by rw [sum_image hi.injOn, ← mul_sum, ht])
  obtain ⟨v, hv, heq⟩ := mem_image.mp hy
  exact hi heq ▸ hv

private lemma divisor_tail {d : ℕ} (hm : ∀ n, misses a d n < d) :
    ∃ M : ℕ, ∀ i ≥ M, d ∣ a i := by
  let T := Set.range (misses a d)
  have hn : T.Nonempty := ⟨_, 0, rfl⟩
  have hb : BddAbove T := ⟨d, fun _ ⟨i, hi⟩ => hi ▸ (hm i).le⟩
  obtain ⟨M, hM⟩ := Nat.sSup_mem hn hb
  refine ⟨M, fun i h => ?_⟩
  by_contra hn'
  have hle : misses a d (i+1) ≤ misses a d M := by
    rw [hM]
    exact le_csSup hb ⟨i+1,rfl⟩
  have he : misses a d (i+1) = misses a d i + 1 := by
    unfold misses
    rw [range_add_one, filter_insert, if_pos hn', card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl i) (mem_range.mp (mem_filter.mp h).1)
  have := misses_mono a d h
  omega

private lemma divisor_enough (h : ASeq a) {d k n : ℕ}
    (hd : 0 < d) (_hk : 2 ≤ k) (hb : misses a d n < d)
    (hc : d*k ≤ misses a (d*k) n) : Enough (scaled a d) k := by
  let V := (range n).filter (fun i => ¬ d*k ∣ a i)
  let W := (range n).filter (fun i => ¬ d ∣ a i)
  let U := V \ W
  let f := fun i => a i / d
  have hv : ∀ i ∈ U, d*f i = a i ∧ ¬d*k ∣ a i := by
    intro i hi
    obtain ⟨hiV,hiW⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hiN,hiD⟩ := mem_filter.mp hiV
    have hdiv : d ∣ a i := by
      by_contra hu
      exact hiW (mem_filter.mpr ⟨hiN,hu⟩)
    exact ⟨Nat.mul_div_cancel' hdiv,hiD⟩
  refine ⟨U.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨i,(hv i hi).1.symm⟩
  · have hinj : Set.InjOn f U := by
      intro i hi j hj he
      apply h.1.injective
      rw [← (hv i hi).1, ← (hv j hj).1, he]
    rw [card_image_iff.mpr hinj]
    have hu : V.card ≤ U.card + W.card := card_le_card_sdiff_add_card
    change W.card < d at hb
    change d*k ≤ V.card at hc
    nlinarith
  · intro y hy hdiv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hv i hi).2 (by rw [← (hv i hi).1]; exact Nat.mul_dvd_mul_left _ hdiv)

/-- Extract a normalized ambient set meeting all the finite modular tests,
retaining an entire tail up to a common divisor. -/
theorem normalize (h : ASeq a) (hg : Mild a) :
    ∃ S : Set ℕ, Free S ∧ (∀ k ≥ 2, Enough S k) ∧
      ∃ w : ℕ → ℕ, StrictMono w ∧ Set.range w ⊆ S ∧
        ∀ c : ℕ, Within (fun n => w (5*n+c)) a := by
  let D : Set ℕ := {d | 0 < d ∧ ∀ n, misses a d n < d}
  have hn : D.Nonempty := ⟨1, by decide, by simp [misses]⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h.scarce hg)
  have hb : BddAbove D := by
    refine ⟨L, fun d hd => ?_⟩
    by_contra! hx
    exact (hL d hx.le).not_ge (hd.2 _).le
  let d := sSup D
  obtain ⟨hd, hm⟩ := show d ∈ D from Nat.sSup_mem hn hb
  obtain ⟨M, hM⟩ := divisor_tail hm
  let w := fun i => a (i+M)/d
  have hw : ∀ i, d*w i = a (i+M) := fun i => Nat.mul_div_cancel' (hM _ (by omega))
  refine ⟨scaled a d, scaled_free h hd, ?_, w, ?_, ?_, ?_⟩
  · intro k hk
    have hnd : d*k ∉ D := by
      intro he
      have hl : d*k ≤ d := le_csSup hb he
      nlinarith
    have hbad : ¬∀ n, misses a (d*k) n < d*k :=
      fun hu => hnd ⟨Nat.mul_pos hd (by omega),hu⟩
    push Not at hbad
    obtain ⟨n, hn⟩ := hbad
    exact divisor_enough h hd hk (hm n) hn
  · intro i j hij
    have ht := h.1 (show i+M < j+M by omega)
    rw [← hw, ← hw] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · rintro x ⟨i,rfl⟩
    exact ⟨i+M,(hw i).symm⟩
  · intro c
    exact Within.of_progression (d := 5) (c := c+M) (r := d) h.1
      (fun i => by simp only [w, add_assoc])

end AGrowth
end
end


/-! ## Partition -/

section
open Finset Filter
open scoped BigOperators
noncomputable section
namespace AGrowth

/-- Only finitely many extra terms are needed to cover every modulus. -/
lemma enlarge {S R : Set ℕ} (hs : ∀ k ≥ 2, Enough S k)
    (hr : ∀ᶠ k : ℕ in atTop, Enough R k) :
    ∃ M : ℕ, ∀ m : ℕ, 0 < m → Covers (R ∪ {x | x ∈ S ∧ x ≤ M}) m := by
  obtain ⟨B, hb⟩ := eventually_atTop.1 hr
  have hlow : ∀ᶠ M : ℕ in atTop, ∀ k ∈ range B, 2 ≤ k →
      Enough (R ∪ {x | x ∈ S ∧ x ≤ M}) k := by
    rw [eventually_all_finset]
    intro k _
    by_cases hk : 2 ≤ k
    · obtain ⟨u, hu, hc, hd⟩ := hs k hk
      filter_upwards [eventually_ge_atTop (u.sup id)] with M hm _
      refine ⟨u, ?_, hc, hd⟩
      intro i hi
      exact Or.inr ⟨hu hi, (Finset.le_sup (f := id) hi).trans hm⟩
    · exact Eventually.of_forall fun _ h => False.elim (hk h)
  obtain ⟨M,hM⟩ := hlow.exists
  refine ⟨M, covers_of_enough (fun k hk => ?_)⟩
  rcases lt_or_ge k B with hl | hl
  · exact hM k (mem_range.mpr hl) hk
  · exact (hb k hl).mono Set.subset_union_left

def block (w : ℕ → ℕ) (c : ℕ) : ℕ → ℕ := fun n => w (5*n + c)

variable {S : Set ℕ} {w : ℕ → ℕ} {M r s : ℕ}

lemma block_A (h : ASeq w) (c : ℕ) : ASeq (block w c) :=
  h.subseq (b := fun n => 5*n+c) fun i j hij => by dsimp; omega

lemma block_sub (hw : Set.range w ⊆ S) (c : ℕ) : Set.range (block w c) ⊆ S := by
  rintro x ⟨i, rfl⟩
  exact hw ⟨5*i+c, rfl⟩

lemma block_disjoint (hw : StrictMono w)
    (hrs : r % 5 ≠ s % 5) : Disjoint (Set.range (block w r)) (Set.range (block w s)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, rfl⟩ ⟨j, he⟩
  unfold block at he
  have := hw.injective he
  omega

lemma block_early (hw : ASeq w) (S : Set ℕ)
    (hr : M ≤ r) (hrem : r % 5 ≠ 0) : Disjoint (Set.range (block w r))
      (Set.range (block w 0) ∪ {x | x ∈ S ∧ x ≤ M}) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hy with h | h
  · exact Set.disjoint_left.mp (block_disjoint hw.1 (s := 0) hrem) hx h
  obtain ⟨n,rfl⟩ := hx
  have hle : w (5*n+r) ≤ M := h.2
  have := hw.index (5*n+r)
  omega

end AGrowth
end
end


/-! ## Orbit -/

section
open Filter Topology
open scoped BigOperators
open Erdos254 Erdos254.PiecewiseAssembly Erdos254.TailSemigroup
open Erdos254.CompactSemigroup Erdos254.CircleEscape Erdos254.TorusOrbit
open Erdos254.TorusCharacterSeparation

noncomputable section
namespace AGrowth

def Diverges (C : Set ℕ) : Prop :=
  ∀ θ : ℝ, Aperiodic θ → Tendsto (phasePartialSum C θ) atTop atTop

section Compact
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]

private lemma map_tail (C : Set ℕ) (f : ℕ → X) (χ : X →ₜ+ UnitAddCircle)
    {g : UnitAddCircle} (hg : g ∈ tailLimit C (fun i => χ (f i))) :
    ∃ x ∈ tailLimit C f, χ x = g := by
  let V := fun n => closure (tailSubsetSums C f n)
  let E := {x | χ x = g}
  have he : IsClosed E := isClosed_eq χ.continuous_toFun continuous_const
  let A := fun n => V n ∩ E
  have hn : ∀ n, (A n).Nonempty := by
    intro n
    have hsub : tailSubsetSums C (fun i => χ (f i)) n ⊆ χ '' V n := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, subset_closure ⟨s, hs, rfl⟩, map_sum χ f s⟩
    have hcl : IsClosed (χ '' V n) := (isClosed_closure.isCompact.image χ.continuous_toFun).isClosed
    obtain ⟨x,hx,hxg⟩ := closure_minimal hsub hcl (Set.mem_iInter.mp hg n)
    exact ⟨x, hx, hxg⟩
  have hd : Directed (fun U W : Set X => U ⊇ W) A := by
    intro i j
    refine ⟨max i j, fun _ h => ?_, fun _ h => ?_⟩
    · exact ⟨closure_mono (tailSubsetSums_mono_cutoff C f (le_max_left _ _)) h.1,h.2⟩
    · exact ⟨closure_mono (tailSubsetSums_mono_cutoff C f (le_max_right _ _)) h.1,h.2⟩
  have hc : ∀ n, IsClosed (A n) := fun _ => isClosed_closure.inter he
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hd hn
    (fun n => (hc n).isCompact) hc
  exact ⟨x, Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hx n).1,
    (Set.mem_iInter.mp hx 0).2⟩

/-- Congruences select a common limit, simultaneously for all finite orders. -/
private lemma residue_limit (C : Set ℕ) (hc : ∀ m, 0 < m → Covers C m)
    (a : X) (n : ℕ) :
    ∃ x : X, x ∈ closure {y | ∃ q, Representable C q ∧ n • a - q • a = y} ∧
      ∀ χ : X →ₜ+ UnitAddCircle, (∃ r : ℕ, 0 < r ∧ r • χ a = 0) → χ x = 0 := by
  let R := fun m : ℕ => {y : X | ∃ q : ℕ, Representable C q ∧ q ≡ n [MOD m] ∧ n • a - q • a = y}
  let A := fun i => closure (R (i+1))
  have hd : Directed (fun U W : Set X => U ⊇ W) A := by
    intro i j
    refine ⟨(i+1)*(j+1)-1, ?_, ?_⟩
    · unfold A
      rw [Nat.sub_add_cancel (show 1 ≤ (i+1)*(j+1) from Nat.mul_pos (by omega) (by omega))]
      apply closure_mono
      rintro _ ⟨q,hq,he,rfl⟩
      exact ⟨q,hq,he.of_dvd (dvd_mul_right _ _), rfl⟩
    · unfold A
      rw [Nat.sub_add_cancel (show 1 ≤ (i+1)*(j+1) from Nat.mul_pos (by omega) (by omega))]
      apply closure_mono
      rintro _ ⟨q,hq,he,rfl⟩
      exact ⟨q,hq,he.of_dvd (dvd_mul_left _ _), rfl⟩
  have hn : ∀ i, (A i).Nonempty := by
    intro i
    obtain ⟨s,hs,hq⟩ := hc (i+1) (by omega) n
    exact ⟨_, subset_closure ⟨_, ⟨s,fun _ h => hs h,rfl⟩, hq, rfl⟩⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hd hn
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  refine ⟨x, ?_, ?_⟩
  · refine closure_mono (s := R (0+1)) ?_ (Set.mem_iInter.mp hx 0)
    rintro _ ⟨q,hq,_,rfl⟩
    exact ⟨q,hq,rfl⟩
  intro χ hχ
  obtain ⟨r,hr,he⟩ := hχ
  have hx' : x ∈ closure (R r) := by
    simpa [A, Nat.sub_add_cancel hr] using Set.mem_iInter.mp hx (r-1)
  have hsub : R r ⊆ {v | χ v = 0} := by
    rintro _ ⟨q,_,hq,rfl⟩
    change χ (n • a - q • a) = 0
    rw [map_sub, map_nsmul, map_nsmul, sub_eq_zero]
    have hred : ∀ t : ℕ, t • χ a = (t%r) • χ a := by
      intro t
      calc
        t • χ a = (t%r + r*(t/r)) • χ a := by rw [Nat.mod_add_div]
        _ = _ := by rw [add_smul, mul_comm r, mul_smul, he, smul_zero, add_zero]
    rw [hred n, hred q, show q%r = n%r from hq]
  exact closure_minimal hsub (isClosed_eq χ.continuous_toFun continuous_const) hx'

end Compact

section Torus
variable {d : Type*} [Fintype d] {C : Set ℕ}

omit [Fintype d] in
private lemma finite_on_generator (hd : Diverges C) (a : UnitAddTorus d)
    (χ : UnitAddTorus d →ₜ+ UnitAddCircle)
    (hz : ∀ y ∈ tailLimit C (fun n => n • a), χ y = 0) :
    ∃ r : ℕ, 0 < r ∧ r • χ a = 0 := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective (χ a)
  change (θ : UnitAddCircle) = χ a at hθ
  by_contra bad
  have hθ' : Aperiodic θ := by
    intro q hq z he
    apply bad
    refine ⟨q,hq,?_⟩
    rw [← hθ, ← AddCircle.coe_nsmul, nsmul_eq_mul', he]
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z, by simp⟩
  obtain ⟨g,hg,hne⟩ := tailLimit_has_nonzero_qsmul C θ 1 (by simpa using hd θ hθ')
  have hf : (fun i : ℕ => χ (i • a)) =
      fun i : ℕ => ((θ * (i:ℝ) : ℝ) : UnitAddCircle) := by
    funext i
    rw [map_nsmul, ← hθ, ← AddCircle.coe_nsmul, nsmul_eq_mul']
  rw [← hf] at hg
  obtain ⟨x,hx,hxg⟩ := map_tail C (fun i => i • a) χ hg
  exact hne (by rw [← hxg, hz x hx, smul_zero])

/-- The residual point selected by the congruences is in the common tail subgroup. -/
private lemma residual_in_tail (hc : ∀ m, 0 < m → Covers C m) (hd : Diverges C)
    (a : UnitAddTorus d) (n : ℕ) :
    ∃ x ∈ tailLimit C (fun i => i • a),
      x ∈ closure {y | ∃ q, Representable C q ∧ n • a - q • a = y} := by
  obtain ⟨x,hx,hχ⟩ := residue_limit C hc a n
  refine ⟨x, ?_, hx⟩
  let f : ℕ → UnitAddTorus d := fun i => i • a
  obtain ⟨H,hH⟩ := compact_add_subsemigroup_is_addSubgroup (tailLimit C f)
    ⟨0,zero_mem_tailLimit C f⟩ (tailLimit_isClosed C f)
    (fun _ hu _ hv => tailLimit_add_mem C f hu hv)
  change x ∈ tailLimit C f
  rw [← hH]
  by_contra hnot
  obtain ⟨k,hk,hn⟩ := exists_character_separating_point H
    (by rw [hH]; exact tailLimit_isClosed C f) hnot
  have hz : ∀ y ∈ tailLimit C f, torusChar k y = 0 := by
    rw [← hH]
    intro y hy
    have ht := hk y hy
    rw [mFourier_eq_torusChar_toCircle] at ht
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa using ht
  have he := hχ (torusChar k) (finite_on_generator hd a (torusChar k) hz)
  exact hn (by rw [mFourier_eq_torusChar_toCircle, he]; simp)


/-- The congruence correction uses a finite set. The second correction is
taken strictly beyond it, so no term is repeated. -/
lemma correct_open (hc : ∀ m, 0 < m → Covers C m) (hd : Diverges C)
    (a : UnitAddTorus d) (n : ℕ) (O : Set (UnitAddTorus d))
    (ho : IsOpen O) (hn : n • a ∈ O) :
    ∃ q, Representable C q ∧ q • a ∈ O := by
  obtain ⟨x,hx,hres⟩ := residual_in_tail hc hd a n
  let W := (fun z => n • a - z + x) ⁻¹' O
  have hw : IsOpen W := ho.preimage ((continuous_const.sub continuous_id).add continuous_const)
  have hxw : x ∈ W := by
    change n • a - x + x ∈ O
    rwa [sub_add_cancel]
  obtain ⟨y,hy,q,hq,rfl⟩ := mem_closure_iff.mp hres W hw hxw
  change n • a - (n • a - q • a) + x ∈ O at hy
  rw [sub_sub_cancel] at hy
  obtain ⟨s,hs,rfl⟩ := hq
  let k := s.sup id + 1
  let V := (fun z => (∑ i ∈ s, i) • a + z) ⁻¹' O
  have hv : IsOpen V := ho.preimage (continuous_const.add continuous_id)
  have hx' : x ∈ closure (tailSubsetSums C (fun i => i • a) k) := Set.mem_iInter.mp hx k
  obtain ⟨v,hv',t,ht,he⟩ := mem_closure_iff.mp hx' V hv hy
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i hsi hti
    have h1 : i ≤ s.sup id := Finset.le_sup (f := id) hsi
    have h2 : s.sup id + 1 ≤ i := (ht i hti).2
    omega
  refine ⟨∑ i ∈ s ∪ t, i, ⟨s ∪ t,?_,rfl⟩, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hs i h
    · exact (ht i h).1
  rw [Finset.sum_union hst, add_smul]
  have htv : (∑ i ∈ t, i) • a = v := by
    rw [Finset.sum_smul]
    exact he
  rw [htv]
  exact hv'

lemma correction_group (hc : ∀ m, 0 < m → Covers C m) (hd : Diverges C)
    (a : UnitAddTorus d) :
    ∃ H : AddSubgroup (UnitAddTorus d), IsClosed (H : Set (UnitAddTorus d)) ∧ a ∈ H ∧
      ∀ x ∈ H, ∀ O : Set (UnitAddTorus d), IsOpen O → x ∈ O →
        ∃ q, Representable C q ∧ q • a ∈ O := by
  let S := (AddSubmonoid.multiples a).topologicalClosure
  have hs : (S : Set (UnitAddTorus d)) = closure (Set.range fun n : ℕ => n • a) := by
    rw [← AddSubmonoid.coe_multiples]
    rfl
  have hcl : IsClosed (S : Set (UnitAddTorus d)) := by rw [hs]; exact isClosed_closure
  obtain ⟨H,hH⟩ := compact_add_subsemigroup_is_addSubgroup (S : Set (UnitAddTorus d)) ⟨0,S.zero_mem⟩
    hcl (fun _ hu _ hv => S.add_mem hu hv)
  refine ⟨H, by rw [hH]; exact hcl, ?_, ?_⟩
  · change a ∈ (H : Set (UnitAddTorus d))
    rw [hH,hs]
    exact subset_closure ⟨1,one_smul _ _⟩
  intro x hx O ho hxO
  change x ∈ (H : Set (UnitAddTorus d)) at hx
  rw [hH,hs] at hx
  obtain ⟨y,hy,n,rfl⟩ := mem_closure_iff.mp hx O ho hxO
  exact correct_open hc hd a n O ho hy

end Torus
end AGrowth
end
end


/-! ## Completion -/

section
open Filter Topology
open scoped BigOperators
open Erdos254 Erdos254.PiecewiseAssembly Erdos254.InfiniteCoinCover
open Erdos254.BFWFromSpectral Erdos254.ConditionalBohrCriterion

noncomputable section
namespace AGrowth

def BoundedGaps (B : Set ℕ) : Prop :=
  ∃ K : ℕ, ∀ n, ∃ s, Representable B s ∧ s ≤ n ∧ n ≤ s + K

lemma bounded_gaps {a : ℕ → ℕ} (ha : ASeq a) (hg : Mild a) :
    BoundedGaps (Set.range a) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.overlap hg)
  have hbound : ∀ b ∈ Set.range a, 1 ≤ b →
      b ≤ (∑ x ∈ smallerCoins (Set.range a) b, x) + a N := by
    rintro _ ⟨i,rfl⟩ _
    rcases le_total i N with hi | hi
    · exact (ha.1.monotone hi).trans (Nat.le_add_left _ _)
    have hsub : (Finset.range i).image a ⊆ smallerCoins (Set.range a) (a i) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha.pos j,ha.1 (Finset.mem_range.mp hj)⟩,
        ⟨j,rfl⟩⟩
    calc
      a i ≤ ∑ j ∈ Finset.range i, a j := hN i hi
      _ = ∑ y ∈ (Finset.range i).image a, y := by rw [Finset.sum_image ha.1.injective.injOn]
      _ ≤ ∑ y ∈ smallerCoins (Set.range a) (a i), y := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨a N,fun n => ?_⟩
  obtain ⟨s,hs,hlo,hhi⟩ := infinite_prefix_growth_gives_syndetic_subsetSums
    (Set.range a) (a N) (Set.infinite_range_of_injective ha.1.injective) hbound n
  exact ⟨_,⟨s,hs,rfl⟩,hlo,hhi⟩

lemma phase_lift {a : ℕ → ℕ} (ha : ASeq a) {C : Set ℕ} (hc : Set.range a ⊆ C)
    (hf : ∀ θ, Aperiodic θ → ¬ Summable (fun i => phase θ (a i))) :
    Diverges C := by
  classical
  intro θ ht
  have hlim := (summable_iff_not_tendsto_nat_atTop_of_nonneg
    (fun i => phase_nonneg θ (a i))).not.mp (hf θ ht)
  rw [not_not] at hlim
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨u,hu⟩ := (hlim.eventually (eventually_ge_atTop b)).exists
  filter_upwards [eventually_ge_atTop (a u)] with n hn
  have hsub : (Finset.range u).image a ⊆ (Finset.Icc 1 n).filter (fun x => x ∈ C) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨ha.pos i,(ha.1 (Finset.mem_range.mp hi)).le.trans hn⟩, hc ⟨i,rfl⟩⟩
  have hid : ∀ x, phase θ x = nearestIntegerDistance (θ*(x:ℝ)) := by
    intro x
    exact abs_sub_round_eq_min _
  calc
    b ≤ ∑ i ∈ Finset.range u, phase θ (a i) := hu
    _ = ∑ y ∈ (Finset.range u).image a, phase θ y := (Finset.sum_image ha.1.injective.injOn).symm
    _ ≤ ∑ y ∈ (Finset.Icc 1 n).filter (fun x => x ∈ C), phase θ y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => phase_nonneg _ _)
    _ = phasePartialSum C θ n := Finset.sum_congr rfl fun x _ => hid x

theorem completion {B₀ B₁ C D : Set ℕ}
    (h0 : BoundedGaps B₀) (h1 : BoundedGaps B₁) (hD : BoundedGaps D)
    (hc : ∀ m, 0 < m → Covers C m) (hd : Diverges C)
    (h01 : Disjoint B₀ B₁) (hBC : Disjoint (B₀ ∪ B₁) C)
    (hBD : Disjoint (B₀ ∪ B₁) D) (hCD : Disjoint C D) :
    ∃ N : ℕ, ∀ n ≥ N, Representable (B₀ ∪ B₁ ∪ C ∪ D) n := by
  let R₀ := {n | Representable B₀ n}
  let R₁ := {n | Representable B₁ n}
  have hg : ∀ i : Fin 2, ∃ K : ℕ, ∀ n : ℕ, ∃ s : ℕ,
      s ∈ (if i = 0 then R₀ else R₁) ∧ s ≤ n ∧ n ≤ s + K := by
    intro i
    by_cases h : i = 0
    · rw [if_pos h]
      exact h0
    · rw [if_neg h]
      exact h1
  obtain ⟨d,α,U,hU,n₀,hn₀,J,hJ,hpiece⟩ := general_bfw_from_spectral R₀ R₁ hg
  let a : UnitAddTorus (Fin d) := fun i => (α i : UnitAddCircle)
  obtain ⟨H,hH,ha,hcorr⟩ := correction_group hc hd a
  obtain ⟨K,hK⟩ := hD
  refine conditional_piecewise_bohr_completeness (B₀ ∪ B₁) C D hBC hBD hCD
    a H hH ha hcorr U hU n₀ hn₀ J hJ ?_ K hK
  intro n hn hna
  obtain ⟨u,hu,v,hv,rfl⟩ := hpiece n hn hna
  exact representable_add_of_disjoint h01 hu hv

end AGrowth
end
end


/-! ## Extract -/

section
open Filter
open scoped BigOperators
open Erdos254.PiecewiseAssembly
noncomputable section
namespace AGrowth

lemma Within.preserves {a b : ℕ → ℕ} (hw : Within b a) (hm : Mild a) : Mild b := by
  obtain ⟨L,hL,h⟩ := hw
  obtain ⟨K,hK,hk⟩ := hm
  refine ⟨K*L^7,by positivity,fun n => ?_⟩
  calc
    _ ≤ a (L*(n+1)-1)^3 := Nat.pow_le_pow_left (h n) _
    _ ≤ K*(L*(n+1))^7 := Mild.prefix hk (by positivity)
    _ = _ := by ring

/-- A necessary structural property under an upper power bound, without doubling. -/
theorem extract_rotation {a : ℕ → ℕ} (ha : ASeq a) (hm : Mild a) :
    ∃ b, Within b a ∧ ASeq b ∧ ∃ θ, Aperiodic θ ∧ Summable (fun i => phase θ (b i)) := by
  classical
  by_contra hf
  obtain ⟨S,hs,hen,w,hw,hsub,hwithin⟩ := normalize ha hm
  have hwa : ASeq w := ⟨hw,hs.mono hsub⟩
  let R := Set.range (block w 0)
  have hsmall : ∀ c, Mild (block w c) :=
    fun c => (hwithin c).preserves hm
  obtain ⟨M,hmod⟩ := enlarge hen (eventually_enough (block_A hwa 0) (hsmall 0))
  let C := R ∪ {x | x ∈ S ∧ x ≤ M}
  have hC : C ⊆ S := Set.union_subset (block_sub hsub 0) (fun _ hy => hy.1)
  have hdiv : Diverges C := phase_lift (block_A hwa 0) Set.subset_union_left
    (fun θ ht hsum => hf ⟨_,hwithin 0,block_A hwa 0,θ,ht,hsum⟩)
  let B := fun i => Set.range (block w (5*M+i))
  have bS (i : ℕ) : B i ⊆ S := block_sub hsub _
  have bg (i : ℕ) : BoundedGaps (B i) := bounded_gaps (block_A hwa _) (hsmall _)
  have h01 : Disjoint (B 1) (B 2) := block_disjoint hw (by omega)
  have h13 : Disjoint (B 1) (B 3) := block_disjoint hw (by omega)
  have h23 : Disjoint (B 2) (B 3) := block_disjoint hw (by omega)
  have hCi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : Disjoint (B i) C :=
    block_early hwa S (by omega) (by omega)
  have h4i (i : ℕ) (hi : i ≤ 3) : Disjoint (B 4) (B i) := block_disjoint hw (by omega)
  obtain ⟨N,hN⟩ := completion (bg 1) (bg 2) (bg 3) hmod hdiv h01
    (disjoint_sup_left.mpr ⟨hCi 1 (by decide) (by decide), hCi 2 (by decide) (by decide)⟩)
    (disjoint_sup_left.mpr ⟨h13, h23⟩) (hCi 3 (by decide) (by decide)).symm
  let U := B 1 ∪ B 2 ∪ C ∪ B 3
  have hu : U ⊆ S := Set.union_subset (Set.union_subset
    (Set.union_subset (bS 1) (bS 2)) hC) (bS 3)
  have hd : Disjoint (B 4) U := disjoint_sup_right.mpr
    ⟨disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨h4i 1 (by decide),h4i 2 (by decide)⟩,
      hCi 4 (by decide) (by decide)⟩,h4i 3 (by decide)⟩
  let y := block w (5*M+4) N
  have hy : y ∈ B 4 := ⟨N,rfl⟩
  have hbig : N ≤ y := (Nat.le_succ N).trans ((block_A hwa _).index N)
  obtain ⟨s, hsu, he⟩ := hN y hbig
  have hys := hs y (bS 4 hy) s (fun _ hi => hu (hsu _ hi)) he
  exact Set.disjoint_left.mp hd hy (hsu _ hys)

end AGrowth
end
end


/-! ## Necessity -/

section
open Filter
noncomputable section
namespace AGrowth

/-- Necessity for an upper bound on the terms alone. -/
theorem necessary {F a : ℕ → ℕ} (hr : Rate F) (hF : Monotone F)
    (ha : ASeq a) (hg : Grows a F) : Cost F := by
  by_contra hf
  have hn : Within a a := ⟨1,by decide,fun i => by simp⟩
  obtain ⟨b,hb,hb',θ,hθ,hs⟩ := extract_rotation ha (hn.mild ha.1 hg hr hF)
  exact must_diverge hb ha.1 hg hr hF hf hb' hθ hs

end AGrowth
end
end


/-! ## Pell -/

section
open Filter
noncomputable section
namespace AGrowth

def alpha : ℝ := Real.sqrt 2
def unitP : ℝ := 3+2*alpha

lemma alpha_sq : alpha^2 = 2 := Real.sq_sqrt (by norm_num)

lemma alpha_lo : 1 ≤ alpha := by
  have h : 0 ≤ alpha := Real.sqrt_nonneg _
  nlinarith [alpha_sq]

lemma alpha_hi : alpha ≤ 2 := by nlinarith [alpha_sq]

lemma unitP_lo : 1 < unitP := by unfold unitP; linarith [alpha_lo]

lemma unitP_hi : unitP ≤ 7 := by unfold unitP; linarith [alpha_hi]

lemma alpha_pos : 0 < alpha := lt_of_lt_of_le zero_lt_one alpha_lo
lemma unitP_pos : 0 < unitP := lt_trans zero_lt_one unitP_lo

private lemma seed {R : ℝ} (hR : 0 ≤ R) :
    ∃ x k : ℕ, R ≤ alpha*x+k ∧ alpha*x+k ≤ R+8 ∧
      1 ≤ alpha*x-k ∧ alpha*x-k < 2 := by
  let u := R/(2*alpha)
  let x := ⌈u⌉₊+1
  let k := ⌊alpha*x⌋₊ - 1
  have ha := alpha_lo
  have ha' := alpha_hi
  have hpos : 0 < 2*alpha := by linarith
  have hx : (x:ℝ) = (⌈u⌉₊:ℝ)+1 := by unfold x; push_cast; rfl
  have ha1 : 1 ≤ alpha*x := by
    exact one_le_mul_of_one_le_of_one_le ha (by rw [hx]; simp)
  have hk : (k:ℝ) = (⌊alpha*x⌋₊:ℝ) - 1 := by
    unfold k
    rw [Nat.cast_sub ((Nat.one_le_floor_iff _).mpr ha1), Nat.cast_one]
  have hlow : R ≤ (⌈u⌉₊:ℝ)*(2*alpha) := (div_le_iff₀ hpos).mp (Nat.le_ceil u)
  have hu : 0 ≤ u := div_nonneg hR hpos.le
  have hhigh : ((⌈u⌉₊:ℝ)-1)*(2*alpha) < R :=
    (lt_div_iff₀ hpos).mp (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hu))
  have h1 : 1 ≤ alpha*x-k := by
    have hfl := Nat.floor_le (show 0 ≤ alpha*x by linarith)
    linarith
  have h2 : alpha*x-k < 2 := by linarith [Nat.lt_floor_add_one (alpha*x)]
  refine ⟨x,k,?_,?_,h1,h2⟩
  · nlinarith only [congrArg (fun y : ℝ => alpha*y) hx, ha, hlow, h2]
  · nlinarith only [congrArg (fun y : ℝ => alpha*y) hx, ha', hhigh, h1]

/-- The integer matrix has eigenvalues 3+2√2 and its reciprocal.
Use the expanding coordinate for position and the other for phase. -/
theorem pell_box (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ x k : ℕ, R*unitP^j ≤ alpha*x+k ∧
      alpha*x+k ≤ (R+8)*unitP^j ∧
      1 ≤ (alpha*x-k)*unitP^j ∧ (alpha*x-k)*unitP^j < 2 := by
  induction j with
  | zero => simpa using seed hR
  | succ j ih =>
    obtain ⟨x,k,hlo,hhi,h1,h2⟩ := ih
    let y := 3*x+2*k
    let z := 4*x+3*k
    have he : alpha*y+z = (alpha*x+k)*unitP := by
      dsimp [y,z,unitP]
      push_cast
      linear_combination -2*(x:ℝ)*alpha_sq
    have hf : (alpha*y-z)*unitP = alpha*x-k := by
      dsimp [y,z,unitP]
      push_cast
      linear_combination (6*(x:ℝ)+4*(k:ℝ))*alpha_sq
    have hp := unitP_pos
    refine ⟨y,z,?_,?_,?_,?_⟩
    · rw [he, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlo hp.le
    · rw [he, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hhi hp.le
    · rwa [pow_succ', ← mul_assoc, hf]
    · rwa [pow_succ', ← mul_assoc, hf]

lemma pick_pell (n j : ℕ) :
    ∃ x k : ℕ, 16*((n:ℝ)+1)*unitP^j ≤ 2*alpha*x ∧
      2*alpha*x ≤ (16*((n:ℝ)+1)+10)*unitP^j ∧
      1 ≤ (alpha*x-k)*unitP^j ∧ (alpha*x-k)*unitP^j < 2 := by
  obtain ⟨x,k,hl,hu,h1,h2⟩ := pell_box j (show 0 ≤ 16*((n:ℝ)+1) by positivity)
  have hpow : 1 ≤ unitP^j := one_le_pow₀ unitP_lo.le
  have hpos : 0 < alpha*x-k := pos_of_mul_pos_left (by linarith : 0 < (alpha*x-k)*unitP^j)
    (by linarith)
  have ht : alpha*x-k < 2 := lt_of_le_of_lt
    (le_mul_of_one_le_right hpos.le hpow) h2
  refine ⟨x,k,?_,?_,h1,h2⟩
  · linarith
  · linarith

lemma power_scale (Z : ℕ → ℝ) (hz : ∀ n, 1 ≤ Z n) (hm : Monotone Z) :
    ∃ f : ℕ → ℕ, Monotone f ∧ ∀ n, Z n ≤ unitP^(f n) ∧ unitP^(f n) ≤ 7*Z n := by
  classical
  have he (n : ℕ) : ∃ j : ℕ, Z n ≤ unitP^j :=
    ((tendsto_pow_atTop_atTop_of_one_lt unitP_lo).eventually (eventually_ge_atTop (Z n))).exists
  let f := fun n => Nat.find (he n)
  have hlow (n : ℕ) : Z n ≤ unitP^(f n) := Nat.find_spec (he n)
  refine ⟨f,fun m n h => Nat.find_min' (he m) ((hm h).trans (hlow n)),fun n => ⟨hlow n,?_⟩⟩
  rcases Nat.eq_zero_or_pos (f n) with h | h
  · rw [h, pow_zero]; linarith [hz n]
  have hp : unitP^(f n-1) < Z n := lt_of_not_ge (Nat.find_min (he n)
    (show f n - 1 < f n by omega))
  calc
    _ = unitP * unitP^(f n-1) := by rw [← pow_succ', Nat.sub_add_cancel h]
    _ ≤ 7*Z n := mul_le_mul unitP_hi hp.le (pow_nonneg unitP_pos.le _) (by norm_num)

end AGrowth
end
end


/-! ## Rotor -/

section
open Finset
open scoped BigOperators
noncomputable section
namespace AGrowth

private lemma indexed {a : ℕ → ℕ} {u : Finset ℕ} (hu : (↑u : Set ℕ) ⊆ Set.range a) :
    ∃ s : Finset ℕ, s.image a = u := by
  induction u using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x u hx ih =>
    obtain ⟨i,rfl⟩ := hu (mem_insert_self x u)
    obtain ⟨s,rfl⟩ := ih (fun _ hi => hu (mem_insert.mpr (Or.inr hi)))
    exact ⟨insert i s, image_insert _ _ _⟩

/-- A thin positive phase band certifies freeness. -/
lemma rotation_int {β : ℝ} {a : ℕ → ℕ} {k : ℕ → ℤ} (hp : ∀ i, 0 < a i) {D : ℕ → ℝ} (ha : StrictMono a)
    (hD : Monotone D) (hd : ∀ n, 1 ≤ D n)
    (hlo : ∀ n, 1 ≤ (β*a n-k n)*D n)
    (hhi : ∀ n, (β*a n-k n)*D n < 2)
    (hsum : ∀ s : Finset ℕ, ∑ i ∈ s, (β*a i-k i) < 1) : ASeq a := by
  let e := fun i => β*a i-k i
  have he : ∀ i, 0 < e i := by
    intro i
    exact pos_of_mul_pos_left (zero_lt_one.trans_le (hlo i)) (zero_le_one.trans (hd i))
  refine ⟨ha,?_⟩
  rintro _ ⟨n,rfl⟩ u hu hu'
  obtain ⟨s,rfl⟩ := indexed hu
  rw [sum_image ha.injective.injOn] at hu'
  change ∑ i ∈ s, a i = a n at hu'
  by_contra hnot
  have hne : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro heq
    subst s
    simp at hu'
    exact (hp n).ne hu'
  have hcard : 2 ≤ s.card := by
    by_contra! hl
    obtain ⟨i,hi⟩ := hne
    have hsi : s = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp (by omega) _ hj i hi),
        fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
    rw [hsi, sum_singleton] at hu'
    exact hnot (mem_image.mpr ⟨i,hi,hu'⟩)
  have hbound (i : ℕ) (hi : i ∈ s) : 1 ≤ e i * D n := by
    have hle : a i ≤ a n := by
      rw [← hu']
      exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
    exact (hlo i).trans (mul_le_mul_of_nonneg_left (hD (ha.le_iff_le.mp hle)) (he i).le)
  have hlow : 2 ≤ (∑ i ∈ s, e i) * D n := by
    calc
      (2:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast hcard
      _ = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s, e i * D n := sum_le_sum hbound
      _ = _ := (sum_mul _ _ _).symm
  have hstrict : e n < ∑ i ∈ s, e i := by
    exact lt_of_mul_lt_mul_right ((hhi n).trans_le hlow) (zero_le_one.trans (hd n))
  have hid : ∑ i ∈ s, e i = β*a n-((∑ i ∈ s, k i:ℤ):ℝ) := by
    unfold e
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hu', Int.cast_sum]
  have hlt : ((∑ i ∈ s, k i:ℤ):ℝ) < k n := by
    change β*a n-k n < _ at hstrict
    linarith
  have hnext : (∑ i ∈ s, k i) + 1 ≤ k n := by
    have hh : ∑ i ∈ s, k i < k n := by exact_mod_cast hlt
    omega
  have hnext' : ((∑ i ∈ s, k i:ℤ):ℝ) + 1 ≤ k n := by exact_mod_cast hnext
  have hsmall : ∑ i ∈ s, e i < 1 := hsum s
  have hpos : 0 < β*a n-k n := he n
  linarith

lemma rotation_free {a k : ℕ → ℕ} {D : ℕ → ℝ} (ha : StrictMono a)
    (hD : Monotone D) (hd : ∀ n, 1 ≤ D n)
    (hlo : ∀ n, 1 ≤ (alpha*a n-k n)*D n)
    (hhi : ∀ n, (alpha*a n-k n)*D n < 2)
    (hsum : ∀ s : Finset ℕ, ∑ i ∈ s, (alpha*a i-k i) < 1) : ASeq a := by
  have hp (i : ℕ) : 0 < a i := by
    have he := pos_of_mul_pos_left (zero_lt_one.trans_le (hlo i)) (zero_le_one.trans (hd i))
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at he
    linarith
  apply rotation_int (β := alpha) (k := fun i => (k i:ℤ)) hp ha hD hd
  · simpa using hlo
  · simpa using hhi
  simpa using hsum

end AGrowth
end
end


/-! ## Build -/

section
open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace AGrowth

variable {F : ℕ → ℕ}

def stepMass (F : ℕ → ℕ) (i : ℕ) : ℝ := 1 / (((i:ℝ)+1)*F (i+1))

lemma condensation (hp : ∀ n, 0 < n → 0 < F n) (hm : Monotone F) :
    Cost F ↔ Summable (stepMass F) := by
  let f := fun n : ℕ => 1/((n:ℝ)*F n)
  have nn : ∀ n, 0 ≤ f n := by intro n; dsimp [f]; positivity
  have dec : ∀ ⦃m n⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hmn h
    have h' := hp m hmn
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.mul_le_mul h (hm h))
  have hu : (fun k : ℕ => (2:ℝ)^k*f (2^k)) = fun j => 1 / (F (2^j):ℝ) := by
    funext k
    dsimp [f]
    have hf : 0 < (F (2^k):ℝ) := by exact_mod_cast hp _ (by positivity)
    push_cast
    field_simp
  have hv : (fun i => f (i+1)) = stepMass F := by
    funext i
    simp only [f,stepMass,Nat.cast_add,Nat.cast_one]
  unfold Cost
  rw [← hu, summable_condensed_iff_of_nonneg nn dec, ← hv, summable_nat_add_iff]

private lemma small_errors {a k : ℕ → ℕ} {D : ℕ → ℝ}
    (hp : ∀ n, 0 < n → 0 < F n)
    {L : ℕ} (hl : 0 < L) (hL : 2*(∑' i, stepMass F i) < L)
    (hs : Summable (stepMass F))
    (hscale : ∀ i : ℕ, (L:ℝ)*((i:ℝ)+1)*F (i+1) ≤ D i)
    (he : ∀ i, (alpha*a i-k i)*D i < 2) :
    ∀ s : Finset ℕ, ∑ i ∈ s, (alpha*a i-k i) < 1 := by
  intro s
  have hl' : (0:ℝ) < L := by positivity
  apply lt_of_mul_lt_mul_left _ hl'.le
  rw [mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, 2 * stepMass F i := by
      apply sum_le_sum
      intro i _
      have hf := hp (i+1) (by omega)
      have h0 : 0 < (L:ℝ)*((i:ℝ)+1)*F (i+1) := by positivity
      have hlo := hscale i
      have hu := (lt_div_iff₀ (h0.trans_le hlo)).mpr (he i)
      calc
        _ ≤ (L:ℝ)*(2 / ((L:ℝ)*((i:ℝ)+1)*F (i+1))) := by
          exact mul_le_mul_of_nonneg_left
            (hu.le.trans (div_le_div_of_nonneg_left (by norm_num) h0 hlo)) hl'.le
        _ = 2 * stepMass F i := by unfold stepMass; field_simp
    _ = 2 * ∑ i ∈ s, stepMass F i := (mul_sum _ _ _).symm
    _ ≤ 2 * ∑' i, stepMass F i := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (by intros; unfold stepMass; positivity)) (by norm_num)
    _ < _ := hL

/-- Sufficiency has no upper growth restriction on F. -/
theorem construct_both (hp : ∀ n, 0 < n → 0 < F n) (hm : Monotone F) (hc : Cost F) :
    ∃ a, ASeq a ∧ Grows a F ∧ ∀ i, (i+1)^2*F (i+1) ≤ a i := by
  have hs := (condensation hp hm).mp hc
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (2 * ∑' i, stepMass F i))
  have hl : 0 < L := by
    have h1 := (le_max_left _ _).trans_lt hL
    exact_mod_cast zero_lt_one.trans h1
  let Z := fun n : ℕ => (L:ℝ)*((n:ℝ)+1)*F (n+1)
  have hz : ∀ n, 1 ≤ Z n := by
    intro n
    unfold Z
    exact_mod_cast (show 1 ≤ L*(n+1)*F (n+1) from Nat.mul_pos (Nat.mul_pos hl (Nat.succ_pos n))
      (hp (n+1) (Nat.succ_pos n)))
  have hmon : Monotone Z := by
    intro m n h
    unfold Z
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left L (Nat.succ_le_succ h))
      (hm (Nat.succ_le_succ h))
  obtain ⟨f,hf,hbound⟩ := power_scale Z hz hmon
  let D := fun i => unitP^(f i)
  have hd (i : ℕ) : 1 ≤ D i := one_le_pow₀ unitP_lo.le
  have hD : Monotone D := fun _ _ h => pow_le_pow_right₀ unitP_lo.le (hf h)
  choose a k hbox using fun i => pick_pell i (f i)
  have hlow (i : ℕ) : 16*((i:ℝ)+1)*D i ≤ 2*alpha*a i := (hbox i).1
  have hhigh (i : ℕ) : 2*alpha*a i ≤ (16*((i:ℝ)+1)+10)*D i := (hbox i).2.1
  have he (i : ℕ) : (alpha*a i-k i)*D i < 2 := (hbox i).2.2.2
  have ha : StrictMono a := by
    intro i j hij
    have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hlt : 2*alpha*a i < 2*alpha*a j := by
      calc
        _ ≤ (16*((i:ℝ)+1)+10)*D i := hhigh i
        _ < 16*((j:ℝ)+1)*D i :=
          mul_lt_mul_of_pos_right (by linarith) (zero_lt_one.trans_le (hd i))
        _ ≤ 16*((j:ℝ)+1)*D j := mul_le_mul_of_nonneg_left (hD hij.le) (by positivity)
        _ ≤ _ := hlow j
    exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith [alpha_lo])
  refine ⟨a, rotation_free (k := k) ha hD hd (fun i => (hbox i).2.2.1) he ?_, ?_, ?_⟩
  · exact small_errors hp hl ((le_max_right _ _).trans_lt hL) hs (fun i => (hbound i).1) he
  case refine_3 =>
    intro i
    have hz : ((i:ℝ)+1)*F (i+1) ≤ D i := by
      apply le_trans _ (hbound i).1
      dsimp [Z]
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ L from hl))
    have hlow' : 4*((i:ℝ)+1)^2*F (i+1) ≤ 4*a i := by
      calc
        _ = 4*((i:ℝ)+1)*(((i:ℝ)+1)*F (i+1)) := by ring
        _ ≤ 16*((i:ℝ)+1)*D i :=
          mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) i]) hz (by positivity) (by positivity)
        _ ≤ 2*alpha*a i := hlow i
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [alpha_hi]) (by positivity)
    have hf' : ((i:ℝ)+1)^2*F (i+1) ≤ a i := by linarith only [hlow']
    exact_mod_cast hf'
  refine ⟨182*L,by positivity,fun i => ?_⟩
  have hfinal : (a i:ℝ) ≤ 182*(L:ℝ)*((i:ℝ)+1)^2*F (i+1) := by
    calc
      (a i:ℝ) ≤ 2*alpha*a i :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [alpha_lo])
      _ ≤ (16*((i:ℝ)+1)+10)*D i := hhigh i
      _ ≤ (26*((i:ℝ)+1))*(7*Z i) := by
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (hbound i).2
          (zero_le_one.trans (hd i)) (by positivity)
      _ = _ := by dsimp [Z]; ring
  exact_mod_cast hfinal

theorem construct (hp : ∀ n, 0 < n → 0 < F n) (hm : Monotone F) (hc : Cost F) :
    ∃ a, ASeq a ∧ Grows a F := by
  obtain ⟨a,ha,hg,_⟩ := construct_both hp hm hc
  exact ⟨a,ha,hg⟩

end AGrowth
end
end


/-! ## Boundary -/

section
open Finset
noncomputable section
namespace AGrowth

/-- Bit length, set to one at zero. -/
def bits (n : ℕ) := Nat.log 2 n + 1

lemma bits_two (j : ℕ) : bits (2^j) = j+1 := by
  unfold bits
  rw [Nat.log_pow (show 1 < 2 by decide)]

lemma bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _
lemma bits_mono : Monotone bits := fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right h)

lemma bits_four (n : ℕ) (hn : 0 < n) : bits n ^ 4 ≤ 4096 * n := by
  have h : ∀ j : ℕ, (j+1)^4 ≤ 4096*2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      by_cases hj : j < 6
      · have h1 := Nat.pow_le_pow_left (show j+1+1 ≤ 8 by omega) 4
        have h2 := Nat.le_mul_of_pos_right 4096 (show 0 < 2^(j+1) by positivity)
        exact h1.trans ((show 8^4 ≤ 4096 by decide).trans h2)
      have h8 : 7*(j+1+1) ≤ 8*(j+1) := by omega
      have hg : (j+1+1)^4 ≤ 2*(j+1)^4 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 7^4 by decide)
        calc
          _ = (7*(j+1+1))^4 := by rw [mul_pow]
          _ ≤ (8*(j+1))^4 := Nat.pow_le_pow_left h8 _
          _ = 8^4*(j+1)^4 := mul_pow _ _ _
          _ ≤ 7^4*2*(j+1)^4 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      rw [pow_succ 2]
      omega
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne'))

def stepLog (F : ℕ → ℕ) (n : ℕ) := bits n * F (bits n)

lemma stepLog_positive {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n) :
    ∀ n, 0 < n → 0 < stepLog F n :=
  fun n _ => Nat.mul_pos (bits_pos _) (hp (bits n) (bits_pos _))

lemma stepLog_mono {F : ℕ → ℕ} (hm : Monotone F) : Monotone (stepLog F) :=
  fun _ _ hij => Nat.mul_le_mul (bits_mono hij) (hm (bits_mono hij))

lemma stepLog_rate {F : ℕ → ℕ} (hr : Rate F) : Rate (stepLog F) := by
  obtain ⟨K,hK,hc⟩ := hr.2
  refine ⟨stepLog_positive hr.1, K*4096, by positivity, fun n hn => ?_⟩
  calc
    _ = (bits n)^3 * (F (bits n))^3 := mul_pow _ _ _
    _ ≤ (bits n)^3 * (K*bits n) := Nat.mul_le_mul_left _ (hc _ (bits_pos _))
    _ = K * (bits n)^4 := by ring
    _ ≤ K * (4096*n) := Nat.mul_le_mul_left _ (bits_four n hn)
    _ = _ := by ring

lemma stepLog_cost {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n) (hm : Monotone F) :
    Cost (stepLog F) ↔ Cost F := by
  rw [condensation hp hm]
  simp only [Cost, stepLog, bits_two, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rfl

def repeatLog (F : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => F
  | k+1 => stepLog (repeatLog F k)

lemma repeatLog_mono {F : ℕ → ℕ} (hm : Monotone F) (k : ℕ) :
    Monotone (repeatLog F k) := by
  induction k with
  | zero => exact hm
  | succ k ih => exact stepLog_mono ih

lemma repeatLog_pos {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n) (k : ℕ) :
    ∀ n, 0 < n → 0 < repeatLog F k n := by
  induction k with
  | zero => exact hp
  | succ k ih => exact stepLog_positive ih

lemma repeatLog_cost {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n) (hm : Monotone F) (k : ℕ) :
    Cost (repeatLog F k) ↔ Cost F := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact (stepLog_cost (repeatLog_pos hp k) (repeatLog_mono hm k)).trans ih

lemma repeatLog_le {F G : ℕ → ℕ} (hle : ∀ n, F n ≤ G n) (k n : ℕ) :
    repeatLog F k n ≤ repeatLog G k n := by
  induction k generalizing n with
  | zero => exact hle n
  | succ k ih => exact Nat.mul_le_mul_left _ (ih (bits n))

lemma critical_rate (k : ℕ) : Rate (repeatLog bits k) := by
  induction k with
  | zero =>
    refine ⟨fun n _ => bits_pos n, 4096, by decide, fun n hn => ?_⟩
    exact le_trans (Nat.pow_le_pow_right (bits_pos _) (show 3 ≤ 4 by decide)) (bits_four n hn)
  | succ k ih => exact stepLog_rate ih

lemma critical_divergence (k : ℕ) : ¬ Cost (repeatLog bits k) := by
  rw [repeatLog_cost (fun n _ => bits_pos n) bits_mono]
  intro h
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa only [Cost, bits_two] using h

def logPower (p : ℝ) (n : ℕ) := ⌈(bits n : ℝ)^p⌉₊

lemma logPower_le {p : ℝ} (hp : p ≤ 1) (n : ℕ) : logPower p n ≤ bits n := by
  have hb : (1:ℝ) ≤ bits n := by exact_mod_cast (show 1 ≤ bits n from bits_pos _)
  exact Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hb hp).trans (by simp))

lemma logPower_pos (p : ℝ) (n : ℕ) : 0 < logPower p n := by
  have h := bits_pos n
  exact Nat.ceil_pos.mpr (by positivity)

lemma logPower_mono {p : ℝ} (hp : 1 < p) : Monotone (logPower p) := by
  intro m n h
  exact Nat.ceil_le_ceil (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast bits_mono h) (by linarith))

lemma logPower_cost {p : ℝ} (hp : 1 < p) : Cost (logPower p) := by
  have hh := (Real.summable_one_div_nat_rpow.mpr hp).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hh
  intro n
  simp only [Function.comp_apply, logPower, bits_two]
  exact one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)

end AGrowth
end
end


/-! ## Criterion -/

section
namespace AGrowth

/-- The growth criterion, with indices shifted by one because Lean starts at zero. -/
theorem criterion {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n)
    (hm : Monotone F) (hc : ∃ L : ℕ, 0 < L ∧ ∀ n, 0 < n → F n ^ 3 ≤ L*n) :
    (∃ a : ℕ → ℕ, ASeq a ∧ Grows a F) ↔
    Summable (fun j : ℕ => 1 / (F (2^j):ℝ)) := by
  constructor
  · rintro ⟨a,ha,hg⟩
    exact necessary ⟨hp,hc⟩ hm ha hg
  · exact construct hp hm

theorem criterion_both {F : ℕ → ℕ} (hr : Rate F) (hm : Monotone F) :
    (∃ a, ASeq a ∧ Grows a F ∧ ∀ i, (i+1)^2 * F (i+1) ≤ a i) ↔
    Summable (fun i : ℕ => 1 / (((i:ℝ)+1) * F (i+1))) := by
  rw [show (fun i : ℕ => 1 / (((i:ℝ)+1) * F (i+1))) = stepMass F from rfl,
    ← condensation hr.1 hm]
  constructor
  · rintro ⟨a,ha,hg,_⟩
    exact necessary hr hm ha hg
  · exact construct_both hr.1 hm

end AGrowth
end


/-! ## MainResult -/

section
open Finset
noncomputable section
namespace AGrowth

/-- The usual formulation by earlier indices. -/
def Standard (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ n, 0 < a n) ∧
    ∀ n, ∀ s : Finset ℕ, s ⊆ range n → ∑ i ∈ s, a i ≠ a n

theorem standard_iff {a : ℕ → ℕ} : Standard a ↔ ASeq a := by
  constructor
  · rintro ⟨hm,_,hf⟩
    refine ⟨hm,?_⟩
    rintro _ ⟨n,rfl⟩ u hu hs
    by_contra hn
    let s := u.preimage a (Set.injOn_of_injective hm.injective)
    have heq : s.image a = u := by
      ext x
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        exact mem_preimage.mp hi
      intro h
      obtain ⟨i,rfl⟩ := hu h
      exact mem_image.mpr ⟨i,mem_preimage.mpr h,rfl⟩
    rw [← heq, sum_image hm.injective.injOn] at hs
    have hsub : s ⊆ range n := by
      intro i hi
      have hl : a i ≤ a n := by rw [← hs]; exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
      have hne : a i ≠ a n := fun he => hn (he ▸ mem_preimage.mp hi)
      exact mem_range.mpr (hm.lt_iff_lt.mp (lt_of_le_of_ne hl hne))
    exact hf n s hsub hs
  · intro h
    refine ⟨h.1,h.pos,?_⟩
    intro n s hs he
    have hsub : (↑(s.image a) : Set ℕ) ⊆ Set.range a := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact ⟨i,rfl⟩
    have hi := h.2 (a n) ⟨n,rfl⟩ _ hsub (by rw [sum_image h.1.injective.injOn]; exact he)
    obtain ⟨i,hsi,hi⟩ := mem_image.mp hi
    exact (h.1 (mem_range.mp (hs hsi))).ne hi

/-- Upper growth only, in the formulation closest to Erdős's question. -/
theorem problem_I_regular {F : ℕ → ℕ} (hp : ∀ n, 0 < n → 0 < F n)
    (hm : Monotone F) (hc : ∃ L : ℕ, 0 < L ∧ ∀ n, 0 < n → F n ^ 3 ≤ L*n) :
    (∃ a : ℕ → ℕ, Standard a ∧ ∃ K : ℕ, 0 < K ∧
      ∀ n, a n ≤ K*(n+1)^2*F (n+1)) ↔
    Summable (fun j : ℕ => 1 / (F (2^j):ℝ)) := by
  simp only [standard_iff]
  exact criterion hp hm hc

/-- For any finite number of iterated logarithms the final exponent must
exceed one, and every larger real exponent is possible. -/
theorem iterated_log_threshold (k : ℕ) (p : ℝ) :
    (∃ a, ASeq a ∧ Grows a (repeatLog (logPower p) k)) ↔ 1 < p := by
  constructor
  · rintro ⟨a,ha,K,hK,hg⟩
    by_contra! hp
    apply critical_divergence k
    apply necessary (critical_rate k) (repeatLog_mono bits_mono k) ha
    exact ⟨K,hK,fun i => (hg i).trans
      (Nat.mul_le_mul_left _ (repeatLog_le (logPower_le hp) k _))⟩
  intro hp
  have hpos := fun n (_ : 0 < n) => logPower_pos p n
  have hmo := logPower_mono hp
  exact construct (repeatLog_pos hpos k) (repeatLog_mono hmo k)
    ((repeatLog_cost hpos hmo k).mpr (logPower_cost hp))

/-- Explicit endpoint using binary length, which is comparable to log n. -/
theorem no_quadratic_log {a : ℕ → ℕ} (ha : Standard a) :
    ¬ ∃ K : ℕ, 0 < K ∧ ∀ i, a i ≤ K*(i+1)^2*(Nat.log 2 (i+1)+1) :=
  fun hg => critical_divergence 0
    (necessary (critical_rate 0) bits_mono (standard_iff.mp ha) hg)


end AGrowth
end
end


/-! ## Density -/

section
open Finset Filter
noncomputable section
namespace AGrowth

variable {a F : ℕ → ℕ}

def tally (a : ℕ → ℕ) := Erdos254.countingFunction (Set.range a)

/-- The shift handles the finite interval before the first term. -/
def Dense (a F : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ x, 0 < x → x ≤ K * (tally a x + 1)^2 * F x

lemma ASeq.tally_le (ha : ASeq a) {x n : ℕ} (hx : x ≤ a n) :
    tally a x ≤ n+1 := by
  classical
  rw [show n+1 = ((range (n+1)).image a).card by
    rw [card_image_of_injective _ ha.1.injective, card_range]]
  unfold tally Erdos254.countingFunction
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hiy,j,rfl⟩ := mem_filter.mp hy
  exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le
    (ha.1.le_iff_le.mp ((mem_Icc.mp hiy).2.trans hx))),rfl⟩

lemma ASeq.at_tally (ha : ASeq a) (x : ℕ) : x < a (tally a x) := by
  classical
  by_contra! h
  have hm : ((range (tally a x + 1)).image a).card ≤ tally a x := by
    unfold tally Erdos254.countingFunction
    apply Finset.card_le_card
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hu := ha.1.monotone (Nat.le_of_lt_succ (mem_range.mp hj))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.pos _,hu.trans h⟩,⟨j,rfl⟩⟩
  rw [card_image_of_injective _ ha.1.injective, card_range] at hm
  omega

lemma Grows.dense (hg : Grows a F) (ha : ASeq a) (hp : ∀ n, 0 < n → 0 < F n)
    (hm : Monotone F) : Dense a F := by
  obtain ⟨K,hK,h⟩ := hg
  refine ⟨K,hK,fun x hx => ?_⟩
  rcases le_total (tally a x + 1) x with ht|ht
  · exact (ha.at_tally x).le.trans
      ((h _).trans (Nat.mul_le_mul_left _ (hm ht)))
  have he : tally a x + 1 ≤ (tally a x + 1)^2 :=
    by simpa using Nat.pow_le_pow_right (Nat.succ_pos (tally a x)) (by decide : 1 ≤ 2)
  exact ht.trans (he.trans ((Nat.le_mul_of_pos_left _ hK).trans
    (Nat.le_mul_of_pos_right _ (hp x hx))))

def SmallRate (F : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < F n) ∧ ∃ L : ℕ, 0 < L ∧ ∀ n, 0 < n → F n ^ 9 ≤ L*n

lemma SmallRate.rate (hf : SmallRate F) : Rate F := by
  obtain ⟨hp,L,hL,h⟩ := hf
  exact ⟨hp,L,hL,fun n hn => (Nat.pow_le_pow_right (hp _ hn) (by decide : 3 ≤ 9)).trans (h _ hn)⟩

lemma Dense.point (hd : Dense a F) (ha : ASeq a) :
    ∃ H : ℕ, 0 < H ∧ ∀ n, a n ≤ H*(n+1)^2*F (a n) := by
  obtain ⟨K,hK,h⟩ := hd
  refine ⟨4*K,by positivity,fun n => ?_⟩
  apply (h (a n) (ha.pos _)).trans
  apply Nat.mul_le_mul_right
  have ht := ha.tally_le (x := a n) (n := n) le_rfl
  calc
    _ ≤ K*(2*(n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

lemma Dense.growth (hd : Dense a F) (ha : ASeq a) (hf : SmallRate F) (hm : Monotone F) :
    ∃ M : ℕ, 0 < M ∧ Rate (fun n => F (M*n^3)) ∧ Grows a (fun n => F (M*n^3)) := by
  obtain ⟨H,hH,h⟩ := hd.point ha
  obtain ⟨hp,L,hL,hl⟩ := hf.rate
  let M := H^3 * L
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,?_,H,hH,fun n => (h n).trans (Nat.mul_le_mul_left _ (hm ?_))⟩
  · obtain ⟨D,hD,hf'⟩ := hf.2
    refine ⟨fun n hn => hp _ (by positivity), D*M, by positivity, fun n hn => ?_⟩
    have he : (F (M*n^3)^3)^3 ≤ (D*M*n)^3 := by
      calc
        _ = F (M*n^3)^9 := by ring
        _ ≤ D*(M*n^3) := hf' _ (by positivity)
        _ = D*M*n^3 := by ring
        _ ≤ (D*M)^3*n^3 := Nat.mul_le_mul_right _
          (by simpa using Nat.pow_le_pow_right (Nat.mul_pos hD hM) (by decide : 1 ≤ 3))
        _ = _ := (mul_pow _ _ _).symm
    by_contra! hlt
    exact he.not_gt (Nat.pow_lt_pow_left hlt (by decide))
  have hb : a n ^ 2 ≤ (M*(n+1)^3)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (ha.pos n)
    calc
      _ = a n ^ 3 := by ring
      _ ≤ (H*(n+1)^2*F (a n))^3 := Nat.pow_le_pow_left (h _) _
      _ = H^3*(n+1)^6*F (a n)^3 := by ring
      _ ≤ H^3*(n+1)^6*(L*a n) := Nat.mul_le_mul_left _ (hl _ (ha.pos _))
      _ = M*(n+1)^6*a n := by unfold M; ring
      _ ≤ M^2*(n+1)^6*a n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (by simpa using Nat.pow_le_pow_right hM (by decide : 1 ≤ 2)))
      _ = _ := by ring
  by_contra! hlt
  exact hb.not_gt (Nat.pow_lt_pow_left hlt (by decide))

lemma cost_from_cubic (hf : Rate F) (hm : Monotone F) {M : ℕ} (hM : 0 < M)
    (hg : Cost (fun n => F (M*n^3))) : Cost F := by
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually
    (eventually_ge_atTop M)).exists
  let f := fun j : ℕ => 1/(F (2^j):ℝ)
  have hstep : Summable (fun j : ℕ => f (3*j + k)) := by
    refine Summable.of_nonneg_of_le (fun _ => by unfold f; positivity) ?_ hg
    intro j
    have hp : 0 < (F (M*(2^j)^3):ℝ) := by exact_mod_cast hf.1 _ (by positivity)
    have he : M*(2^j)^3 ≤ 2^(3*j+k) := by
      rw [pow_add, mul_comm 3 j, pow_mul, mul_comm M]
      exact Nat.mul_le_mul_left _ hk
    exact one_div_le_one_div_of_le hp (by exact_mod_cast hm he)
  exact (summable_indicator_mod_iff (cost_anti hf hm) ((k:ℕ) : ZMod 3)).mp
    ((summable_indicator_mod_iff_summable 3 k f).mpr hstep)

theorem density_criterion (hf : SmallRate F) (hm : Monotone F) :
    (∃ a, ASeq a ∧ Dense a F) ↔ Cost F := by
  constructor
  · rintro ⟨a,ha,hd⟩
    obtain ⟨M,hM,hR,hG⟩ := hd.growth ha hf hm
    have hmo : Monotone (fun n : ℕ => F (M*n^3)) := fun _ _ h =>
      hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    exact cost_from_cubic hf.rate hm hM (necessary hR hmo ha hG)
  intro hc
  obtain ⟨a,ha,hg⟩ := construct hf.1 hm hc
  exact ⟨a,ha,hg.dense ha hf.1 hm⟩

end AGrowth
end
end


/-! ## DensityLog -/

section
open Finset
noncomputable section
namespace AGrowth

lemma bits_ten (n : ℕ) (hn : 0 < n) : bits n ^ 10 ≤ 16^10 * n := by
  have h : ∀ j : ℕ, (j+1)^10 ≤ 16^10*2^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      by_cases hj : j < 14
      · have h1 := Nat.pow_le_pow_left (show j+1+1 ≤ 16 by omega) 10
        exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have h8 : 15*(j+1+1) ≤ 16*(j+1) := by omega
      have hg : (j+1+1)^10 ≤ 2*(j+1)^10 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < 15^10 by decide)
        calc
          _ = (15*(j+1+1))^10 := by rw [mul_pow]
          _ ≤ (16*(j+1))^10 := Nat.pow_le_pow_left h8 _
          _ = 16^10*(j+1)^10 := mul_pow _ _ _
          _ ≤ 15^10*2*(j+1)^10 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      rw [pow_succ 2]
      omega
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne'))

lemma critical_small (k : ℕ) : SmallRate (repeatLog bits k) := by
  induction k with
  | zero =>
    refine ⟨fun n _ => bits_pos n, 16^10, by decide, fun n hn => ?_⟩
    exact (Nat.pow_le_pow_right (bits_pos _) (by decide : 9 ≤ 10)).trans (bits_ten n hn)
  | succ k ih =>
    obtain ⟨hp,D,hD,h⟩ := ih
    refine ⟨stepLog_positive hp, D*16^10, by positivity, fun n hn => ?_⟩
    calc
      _ = (bits n)^9 * (repeatLog bits k (bits n))^9 := mul_pow _ _ _
      _ ≤ (bits n)^9 * (D*bits n) := Nat.mul_le_mul_left _ (h _ (bits_pos _))
      _ = D * (bits n)^10 := by ring
      _ ≤ D * (16^10*n) := Nat.mul_le_mul_left _ (bits_ten n hn)
      _ = _ := by ring

/-- An explicit infinitely-often statement in terms of the counting function. -/
theorem thin_points {a : ℕ → ℕ} (ha : Standard a) (k B M : ℕ) :
    ∃ x ≥ M, B * (tally a x + 1)^2 * repeatLog bits k x < x := by
  by_contra! hx
  apply critical_divergence k
  apply (density_criterion (critical_small k) (repeatLog_mono bits_mono k)).mp
  refine ⟨a,standard_iff.mp ha,B+M+1,by omega,fun x hpos => ?_⟩
  rcases le_total M x with ht|ht
  · exact (hx x ht).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  exact (show x ≤ B+M+1 by omega).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ ((critical_small k).1 _ hpos)))

theorem density_threshold (k : ℕ) (p : ℝ) :
    (∃ a, Standard a ∧ Dense a (repeatLog (logPower p) k)) ↔ 1 < p := by
  constructor
  · rintro ⟨a,ha,K,_,h⟩
    by_contra! hp
    obtain ⟨x,hx,hl⟩ := thin_points ha k K 1
    exact hl.not_ge ((h _ hx).trans (Nat.mul_le_mul_left _
      (repeatLog_le (logPower_le hp) k x)))
  intro hp
  obtain ⟨a,ha,hg⟩ := (iterated_log_threshold k p).mpr hp
  exact ⟨a,standard_iff.mpr ha,hg.dense ha (repeatLog_pos (fun n _ => logPower_pos p n) k)
    (repeatLog_mono (logPower_mono hp) k)⟩

end AGrowth
end
end


/-! ## TwoBlocks -/

section
open Finset Filter
noncomputable section
namespace AGrowth

variable {θ : ℝ} {a : ℕ → ℕ} {q N T H : ℕ}

lemma fit_of_narrow {N T : ℕ} (hn : 16 ≤ N) (ht : 0 < T)
    (ha : StrictMono a) (hbd : ∀ i < N, a i ≤ N*T)
    (hcost : 4000*(T:ℝ)*bill a θ N < N) :
    ∃ q, Fits θ N T q := by
  classical
  let s := Finset.Ico (N/2) N
  let t := 1 / (1000*(T:ℝ))
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : 1000*(T:ℝ)*t = 1 := by unfold t; field_simp
  let good := fun i => phase θ (a i) ≤ t
  have hc : N ≤ 4*(s.filter good).card := by
    by_contra! hl
    let b := s.filter (fun i => ¬good i)
    have hbad : N ≤ 4*b.card := by
      have he : (s.filter good).card + b.card = N - N/2 := by
        rw [← Nat.card_Ico]
        exact card_filter_add_card_filter_not _
      omega
    have hcst : (b.card:ℝ)*t ≤ bill a θ N := by
      calc
        _ = ∑ _i ∈ b, t := by simp
        _ ≤ ∑ i ∈ b, phase θ (a i) := sum_le_sum fun i hi =>
          le_of_not_ge (mem_filter.mp hi).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
    have hnb : (N:ℝ) ≤ 4*b.card := by exact_mod_cast hbad
    linarith only [hnb,hcost,
      congrArg (fun y : ℝ => 4*b.card*y) ht1,
      mul_le_mul_of_nonneg_left hcst (Nat.cast_nonneg T : (0:ℝ) ≤ T)]
  exact window hn ht hc
    (fun i hi => hbd i (mem_Ico.mp (mem_filter.mp hi).1).2)
    ha ht0 ht1 (fun _ hi => (mem_filter.mp hi).2)

def divisibleBlock (a : ℕ → ℕ) (q H : ℕ) : Finset ℕ :=
  ((Ico (H/2) H).filter (fun i => q ∣ a i)).image a

lemma divisibleBlock_prop (ha : StrictMono a) {x : ℕ} (hx : x ∈ divisibleBlock a q H) :
    x ∈ Set.range a ∧ (q ∣ x ∧ x ≤ a (H-1)) ∧
      ∃ i ∈ Ico (H/2) H, a i = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hit,hdiv⟩ := mem_filter.mp hi
  have := (mem_Ico.mp hit).2
  exact ⟨⟨i,rfl⟩,⟨hdiv,ha.monotone (by omega)⟩,i,hit,rfl⟩

lemma Fits.abundant (h : Fits θ N T q) (ha : StrictMono a)
    (hb : ∀ i < N, a i ≤ N*T) (hh : H ≤ N) (hc : 8*(q:ℝ)*bill a θ H < H) :
    H ≤ 4*(divisibleBlock a q H).card := by
  classical
  obtain ⟨p,hp,_,he⟩ := h
  let s := Ico (H/2) H
  let U := s.filter (fun i => ¬q ∣ a i)
  have hsmall : (U.card:ℝ) ≤ 2*(q:ℝ)*bill a θ H := by
    calc
      _ = ∑ _i ∈ U, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ U, 2*(q:ℝ)*phase θ (a i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hdiv⟩ := mem_filter.mp hi
        have hi' := hb _ (lt_of_lt_of_le (mem_Ico.mp hi).2 hh)
        apply hp.phase_lb _ hdiv
        apply le_trans _ he
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact_mod_cast Nat.mul_le_mul_left 8 hi'
      _ = 2*(q:ℝ) * ∑ i ∈ U, phase θ (a i) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => phase_nonneg _ _)
        (by positivity)
  have hu : 4*U.card < H := by
    exact_mod_cast (show 4*(U.card:ℝ) < H by linarith only [hsmall,hc])
  have hg : (divisibleBlock a q H).card + U.card = H-H/2 := by
    unfold divisibleBlock U s
    rw [card_image_of_injective _ ha.injective,card_filter_add_card_filter_not,Nat.card_Ico]
  omega

lemma two_blocks (ha : ASeq a) (h : Fits θ N T q)
    (hb : ∀ i < N, a i ≤ N*T) (hh : 2*H ≤ N) (hn : 0 < N)
    (hs : 64 * a (H-1) ≤ q*N) (hc : 4000*(T:ℝ)*bill a θ N < N)
    (hc' : 8*(q:ℝ)*bill a θ H < H) :
    q*H ≤ 32*T := by
  have hq : 0 < q ∧ q ≤ 8*T := by
    obtain ⟨_,hp,hq,_⟩ := h
    exact ⟨hp.1,hq⟩
  let P := divisibleBlock a q H
  let Y := divisibleBlock a q N
  have hp : H ≤ 4*P.card := h.abundant ha.1 hb (by omega) hc'
  have hy : N ≤ 4*Y.card := by
    apply h.abundant ha.1 hb le_rfl
    have hq' : 8*(q:ℝ) ≤ 4000*T := by exact_mod_cast (by omega : 8*q ≤ 4000*T)
    exact (mul_le_mul_of_nonneg_right hq' (bill_nonneg _ _ _)).trans_lt hc
  have hdis : Disjoint P Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy'
    obtain ⟨i,hi,hix⟩ := (divisibleBlock_prop ha.1 hx).2.2
    obtain ⟨j,hj,hjx⟩ := (divisibleBlock_prop ha.1 hy').2.2
    have hij := ha.1.injective (hix.trans hjx.symm)
    have := (mem_Ico.mp hi).2
    have := (mem_Ico.mp hj).1
    omega
  have hv := ha.2.pack P Y
    (fun _ hi => (divisibleBlock_prop ha.1 hi).1)
    (fun _ hi => (divisibleBlock_prop ha.1 hi).1)
    hdis hq.1 (A := a (H-1)) (B := a (N-1))
    (fun _ hi => (divisibleBlock_prop ha.1 hi).2.1)
    (fun _ hi => (divisibleBlock_prop ha.1 hi).2.1)
  have hx : q*P.card*N ≤ 8*(N*T) := by
    have h1 : q*(P.card*N) ≤ q*((P.card+1)*(4*Y.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) hy)
    nlinarith only [h1,hv,Nat.mul_le_mul_left P.card hs,hb (N-1) (by omega)]
  apply Nat.le_of_mul_le_mul_right _ hn
  nlinarith only [hx,Nat.mul_le_mul_left q (Nat.mul_le_mul_right N hp)]

end AGrowth
end
end


/-! ## Companion -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ}

lemma choose_companion (ha : ASeq a) {q N k : ℕ} (hn : 64*a 0 ≤ N) (hq : 0 < q)
    (ht : q*N ≤ 16*a (N-1)) (hk : N = 2^k) :
    ∃ u : ℕ, 2*(2^u) ≤ N ∧ 64*a (2^u-1) ≤ q*N ∧ q*N < 64*a (2*2^u-1) := by
  let s := (range (N+1)).filter (fun u => 2^u ≤ N ∧ 64*a (2^u-1) ≤ q*N)
  have hn' : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by decide) (ha.pos _)) hn
  have hs : s.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [pow_zero]
    exact ⟨hn',hn.trans (Nat.le_mul_of_pos_left _ hq)⟩
  let u := s.max' hs
  have hu : u ∈ s := max'_mem _ _
  obtain ⟨hup,hm⟩ := (mem_filter.mp hu).2
  have hnot : u+1 ∉ s := fun h => (Nat.lt_irrefl u) (le_max' s (u+1) h)
  have hv : u < k := by
    have h1 : 2^u ≤ (2:ℕ)^k := hk ▸ hup
    have hle := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp h1
    apply lt_of_le_of_ne hle
    intro he
    rw [he, ← hk] at hm
    have := ha.pos (N-1)
    omega
  have he : 2*2^u ≤ N := by
    rw [hk,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hv
  refine ⟨u,he,hm,?_⟩
  by_contra! hx
  apply hnot
  apply mem_filter.mpr
  have hl : u < 2^u := Nat.lt_two_pow_self
  exact ⟨mem_range.mpr (by omega),by rw [pow_succ']; exact ⟨he,hx⟩⟩

def blockConstant (K : ℕ) := 64^3 * K * 2^7 * 32^7

lemma blockConstant_pos {K : ℕ} (hk : 0 < K) : 0 < blockConstant K := by
  unfold blockConstant
  positivity

lemma companion_small {q N H T K A : ℕ}
    (hs : N ≤ q^2) (hb : q*N ≤ 64*A) (ha : A^3 ≤ K*(2*H)^7) (hq : q*H ≤ 32*T) :
    N^8 ≤ blockConstant K * T^7 := by
  calc
    N^8 = N^5*N^3 := by ring
    _ ≤ (q^2)^5 * N^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 5)
    _ = q^7 * (q*N)^3 := by ring
    _ ≤ q^7 * (64*A)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = q^7 * 64^3 * A^3 := by ring
    _ ≤ q^7 * 64^3 * (K * (2*H)^7) := Nat.mul_le_mul_left _ ha
    _ = 64^3 * K * 2^7 * (q*H)^7 := by ring
    _ ≤ 64^3 * K * 2^7 * (32*T)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 7)
    _ = _ := by unfold blockConstant; ring

lemma fine_width (ha : ASeq a) {N : ℕ} (hn : 0 < N) :
    ∃ T : ℕ, 0 < T ∧ (∀ i < N, a i ≤ N*T) ∧ N*T ≤ 2*a (N-1) := by
  let X := a (N-1)
  have hX : N ≤ X := by
    have := ha.index (N-1)
    rw [Nat.sub_add_cancel hn] at this
    exact this
  refine ⟨X/N+1,Nat.succ_pos _,fun i hi => ?_,?_⟩
  · apply (ha.1.monotone (by omega : i ≤ N-1)).trans
    have h : X < (X/N+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    rw [mul_comm]
    exact h.le
  change N * (X/N+1) ≤ 2*X
  rw [mul_add,mul_one,mul_comm N]
  have := Nat.div_mul_le_self X N
  omega

end AGrowth
end
end


/-! ## Charges -/

section
open Filter Finset
noncomputable section
namespace AGrowth

def grid (j : ℕ) := (128:ℕ)^j

lemma grid_formula (j : ℕ) : grid j = (2^j)^7 := by
  rw [← pow_mul, mul_comm j 7, pow_mul]
  rfl

lemma grid_tends : Tendsto grid atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma grid_bound (n : ℕ) : ∑ j ∈ range (n+1), (grid j:ℝ) ≤ 2*grid n := by
  induction n with
  | zero => simp [grid]
  | succ n ih =>
    rw [sum_range_succ]
    have h : (grid (n+1):ℝ) = (grid n:ℝ)*128 := by simp [grid,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) (grid n)]

lemma grid_test {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hdm : ∀ ⦃m n⦄, 0 < m → m ≤ n → d n ≤ d m) :
    Summable (fun j => (grid j:ℝ) * d (grid j)) → Summable d := by
  have hsd : SuccDiffBounded 128 grid := by
    intro n
    simp only [grid,pow_succ,smul_eq_mul]
    omega
  have hp (n : ℕ) : 0 < grid n := by unfold grid; positivity
  have hm : StrictMono grid := pow_right_strictMono₀ (by decide)
  intro hs
  apply (summable_schlomilch_iff_of_nonneg hd hdm hp hm (by decide : (128:ℕ) ≠ 0) hsd).mp
  apply (hs.mul_left 127).congr
  intro j
  simp only [grid,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- A fixed budget can be reused at geometrically separated sizes.
The largest affordable size dominates the sum of all smaller charges. -/
lemma grid_charges {d g h b : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hdm : ∀ ⦃m n⦄, 0 < m → m ≤ n → d n ≤ d m)
    (hg : ∀ j, 0 ≤ g j) (hh : ∀ u, 0 ≤ h u) (hb : ∀ u, 0 ≤ b u)
    (sg : Summable g) (sh : Summable h)
    (he : ∀ᶠ j : ℕ in atTop, (grid j:ℝ)*d (grid j) ≤ g j ∨
       ∃ u, d (grid j) ≤ b u ∧ (grid j:ℝ)*b u ≤ h u) : Summable d := by
  classical
  let p := fun u j => (grid j:ℝ) * b u ≤ h u
  let F := fun z : ℕ × ℕ => if p z.1 z.2 then (grid z.2:ℝ) * b z.1 else 0
  have hn : 0 ≤ F := by
    intro z
    dsimp [F]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hb _)
    exact le_rfl
  have hfin (u : ℕ) (s : Finset ℕ) : ∑ j ∈ s, F (u,j) ≤ 2*h u := by
    let t := s.filter (p u)
    have hr : ∑ j ∈ s, F (u,j) = ∑ j ∈ t, (grid j:ℝ)*b u := by
      simp only [t,sum_filter,F]
    rw [hr]
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht,sum_empty]
      linarith [hh u]
    let m := t.max' ht
    have hmp : (grid m:ℝ)*b u ≤ h u := (mem_filter.mp (max'_mem t ht)).2
    have hsub : t ⊆ range (m+1) := fun j hj => mem_range.mpr
      (Nat.lt_succ_of_le (le_max' t j hj))
    rw [← sum_mul]
    have hle := (sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Nat.cast_nonneg (α := ℝ) (grid j))).trans (grid_bound m)
    linarith only [mul_le_mul_of_nonneg_right hle (hb u),hmp]
  have hsF : Summable F := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun u => summable_of_sum_le (fun j => hn (u,j)) (hfin u),?_⟩
    exact Summable.of_nonneg_of_le (fun u => tsum_nonneg (fun j => hn (u,j)))
      (fun u => Real.tsum_le_of_sum_le (fun j => hn (u,j)) (hfin u)) (sh.mul_left 2)
  let R := fun z : ℕ × ℕ => F (z.2,z.1)
  have hR : 0 ≤ R := fun z => hn (z.2,z.1)
  have sr : Summable R := hsF.comp_injective (Equiv.prodComm ℕ ℕ).injective
  obtain ⟨srows,stot⟩ := (summable_prod_of_nonneg hR).mp sr
  apply grid_test hd hdm
  apply (sg.add stot).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with j hj
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hd _))]
  change _ ≤ g j + ∑' u, R (j,u)
  rcases hj with hj | ⟨u,hb',hp⟩
  · exact hj.trans (le_add_of_nonneg_right (tsum_nonneg (fun u => hR (j,u))))
  have hle : (grid j:ℝ)*d (grid j) ≤ R (j,u) := by
    change _ ≤ if p u j then (grid j:ℝ) * b u else 0
    rw [if_pos hp]
    exact mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)
  exact (hle.trans ((srows j).le_tsum u (fun v _ => hR (j,v)))).trans
    (le_add_of_nonneg_left (hg j))

end AGrowth
end
end


/-! ## Profile -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {d : ℕ → ℝ} {θ : ℝ}

def Weights (a : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ d n) ∧ (∀ ⦃m n⦄, 0 < m → m ≤ n → d n ≤ d m) ∧
    (∀ n, 0 < n → (a (n-1):ℝ) * d n ≤ n)

lemma geometric_payment {N K T j : ℕ} (hk : 0 < K) (_ht : 0 < T)
    (he : N = grid j) (hb : N^8 ≤ blockConstant K * T^7) {x : ℝ} (hx : 0 ≤ x)
    (hT : (T:ℝ)*x ≤ 2) :
    (N:ℝ)*x ≤ 2*(blockConstant K:ℝ)*(1/2:ℝ)^j := by
  have hle : N*2^j ≤ blockConstant K * T := by
    have hp : (N*2^j)^7 ≤ (blockConstant K * T)^7 := by
      rw [mul_pow,← grid_formula,← he,← pow_succ,mul_pow]
      exact hb.trans (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (blockConstant_pos hk) (by decide : 1 ≤ 7)))
    by_contra! hlt
    exact hp.not_gt (Nat.pow_lt_pow_left hlt (by decide))
  have hle' : (N:ℝ)*2^j ≤ (blockConstant K:ℝ)*T := by exact_mod_cast hle
  rw [div_pow,one_pow,← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr
  linarith only [mul_le_mul_of_nonneg_right hle' hx,
    mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) (blockConstant K))]

lemma dual_charge {N H q : ℕ} (hq : 0 < q) (hw : Weights a d)
    (hp : 0 < H) (hb : q*N < 64*a (2*H-1))
    (hc : (H:ℝ) ≤ 8*(q:ℝ)*bill a θ H) :
    (N:ℝ)*d (2*H) ≤ 1024*bill a θ H := by
  have hq' : (0:ℝ) < q := by positivity
  have hb' : (q:ℝ)*N ≤ 64*(a (2*H-1):ℝ) := by exact_mod_cast hb.le
  have hd : (a (2*H-1):ℝ)*d (2*H) ≤ 2*H := by
    exact_mod_cast hw.2.2 (2*H) (by positivity)
  apply le_of_mul_le_mul_left _ hq'
  linarith only [hc,hd,mul_le_mul_of_nonneg_right hb' (hw.1 (2*H))]

/-- A weighted summability theorem for sequences admitting a finite irrational phase sum.
No doubling or lower bound on the terms beyond positivity and strict increase is used. -/
theorem finite_phase_weights (ha : ASeq a) (hm : Mild a)
    (hi : Aperiodic θ) (hs : Summable (fun n => phase θ (a n))) (hw : Weights a d) :
    Summable d := by
  obtain ⟨K,hK,hk⟩ := hm
  let g := fun j : ℕ =>
    8000 * bill a θ (grid j) + 2*(blockConstant K:ℝ)*(1/2:ℝ)^j
  let h := fun u : ℕ => 1024 * bill a θ (2^u)
  have sg : Summable g := by
    have h1 : Summable (fun j => bill a θ (grid j)) := by
      simpa only [grid_formula] using (summable_bills hs 7 (by decide))
    have h2 : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.mul_left 8000).add (h2.mul_left _)
  have sh : Summable h := by
    simpa only [h,pow_one] using (summable_bills hs 1 (by decide)).mul_left 1024
  apply grid_charges (b := fun u => d (2*2^u)) hw.1 hw.2.1
    (fun _ => add_nonneg (mul_nonneg (by norm_num) (bill_nonneg _ _ _)) (by positivity))
    (fun _ => mul_nonneg (by norm_num) (bill_nonneg _ _ _)) (fun _ => hw.1 _) sg sh
  filter_upwards [grid_tends.eventually (eventually_ge_atTop 16),
    grid_tends.eventually (eventually_ge_atTop (64*a 0)),
    grid_tends.eventually (no_small_fit ha ⟨K,hK,hk⟩ hi hs)] with j hn hn' hnq
  let N := grid j
  have hn0 : 0 < N := lt_of_lt_of_le (by decide : 0 < 16) hn
  obtain ⟨T,ht,hbd,hT⟩ := fine_width ha hn0
  have hT' : (T:ℝ) * d N ≤ 2 := by
    have h1 : (N:ℝ)*T ≤ 2*(a (N-1):ℝ) := by exact_mod_cast hT
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [mul_le_mul_of_nonneg_right h1 (hw.1 N),hw.2.2 N hn0]
  by_cases hc : 4000*(T:ℝ)*bill a θ N < N
  · obtain ⟨q,hfit⟩ := fit_of_narrow hn ht ha.1 hbd hc
    have hq2 := hnq T q ht hbd hfit
    have hq : 0 < q ∧ q ≤ 8*T := by
      obtain ⟨_,hp,hqt,_⟩ := hfit
      exact ⟨hp.1,hqt⟩
    have hmx : q*N ≤ 16*a (N-1) := by
      nlinarith only [hT,Nat.mul_le_mul_right N hq.2]
    obtain ⟨u,hun,hub,hul⟩ := choose_companion ha hn' hq.1 hmx
      (show N = 2^(j*7) by rw [pow_mul]; exact grid_formula j)
    let H := 2^u
    rcases le_or_gt (H:ℝ) (8*(q:ℝ)*bill a θ H) with hb | hb
    · exact Or.inr ⟨u,hw.2.1 (by positivity) hun,dual_charge hq.1 hw (by positivity) hul hb⟩
    have hqt := two_blocks ha hfit hbd hun hn0 hub hc hb
    have hsmall := companion_small hq2.le hul.le (Mild.prefix hk (by positivity)) hqt
    exact Or.inl ((geometric_payment hK ht rfl hsmall (hw.1 N) hT').trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (bill_nonneg _ _ _))))
  left
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*(blockConstant K:ℝ)*(1/2:ℝ)^j))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < T)
  linarith only [mul_le_mul_of_nonneg_left hT' (Nat.cast_nonneg (α := ℝ) N),le_of_not_gt hc]

end AGrowth
end
end


/-! ## Envelope -/

section
open Filter Finset Topology
noncomputable section
namespace AGrowth

variable {a b : ℕ → ℕ} {d : ℕ → ℝ}

lemma within_weights (ha : ASeq b) (hm : Mild b) (hh : Within b a)
    (hw : Weights a d) {θ : ℝ} (hi : Aperiodic θ)
    (hs : Summable (fun i => phase θ (b i))) : Summable d := by
  obtain ⟨L,hL,hl⟩ := hh
  have hL' : (0:ℝ) < L := by positivity
  let e := fun n => d (L*n) / L
  have hw' : Weights b e := by
    refine ⟨fun _ => div_nonneg (hw.1 _) hL'.le,
      fun m n h h' => div_le_div_of_nonneg_right
        (hw.2.1 (Nat.mul_pos hL h) (Nat.mul_le_mul_left _ h')) hL'.le,?_⟩
    intro n hn
    dsimp [e]
    rw [← mul_div_assoc, div_le_iff₀ hL']
    have hbound := hl (n-1)
    rw [Nat.sub_add_cancel hn] at hbound
    calc
      _ ≤ (a (L*n-1):ℝ) * d (L*n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (hw.1 _)
      _ ≤ (↑(L*n:ℕ):ℝ) := hw.2.2 _ (Nat.mul_pos hL hn)
      _ = _ := by push_cast; ring
  have se := finite_phase_weights ha hm hi hs hw'
  let f := fun n => d (n+1)
  have hf : Antitone f := fun _ _ h => hw.2.1 (Nat.succ_pos _) (Nat.succ_le_succ h)
  letI : NeZero L := ⟨hL.ne'⟩
  have ss : Summable (fun n => f (L*n+(L-1))) := by
    apply (((summable_nat_add_iff 1).mpr se).mul_right (L:ℝ)).congr
    intro n
    dsimp [e,f]
    rw [div_mul_cancel₀ _ hL'.ne',Nat.mul_add,Nat.mul_one]
    congr 1
    omega
  rw [← summable_nat_add_iff 1]
  exact (summable_indicator_mod_iff hf ((L-1:ℕ) : ZMod L)).mp
    ((summable_indicator_mod_iff_summable L (L-1) f).mpr ss)

/-- Every nonnegative decreasing sequence dominated by n/a_n is summable. -/
theorem weighted_obstruction (ha : ASeq a) (hm : Mild a) (hw : Weights a d) :
    Summable d := by
  obtain ⟨b,hb,hb',θ,hθ,hs⟩ := extract_rotation ha hm
  exact within_weights hb' (hb.preserves hm) hb hw hθ hs

def maxSlope (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    (range n).sup' (nonempty_range_iff.mpr h.ne') (fun i => (a i:ℝ)/((i:ℝ)+1))
  else 0

lemma slope_le {n i : ℕ} (h : i < n) : (a i:ℝ)/((i:ℝ)+1) ≤ maxSlope a n := by
  have hn : 0 < n := by omega
  rw [maxSlope,dif_pos hn]
  exact le_sup' (fun i => (a i:ℝ)/((i:ℝ)+1)) (mem_range.mpr h)

lemma maxSlope_pos (ha : ASeq a) {n : ℕ} (hn : 0 < n) : 0 < maxSlope a n := by
  have h := ha.pos 0
  exact lt_of_lt_of_le (by positivity) (slope_le hn)

lemma maxSlope_mono {m n : ℕ} (hp : 0 < m) (h : m ≤ n) :
    maxSlope a m ≤ maxSlope a n := by
  rw [maxSlope,dif_pos hp]
  exact sup'_le _ _ (fun i hi => slope_le (lt_of_lt_of_le (mem_range.mp hi) h))

/-- The running maximum of the average slopes replaces pointwise doubling. -/
theorem slope_series (ha : ASeq a) (hm : Mild a) :
    Summable (fun n => 1 / maxSlope a n) := by
  apply weighted_obstruction ha hm
  refine ⟨?_,fun _ _ hp h => one_div_le_one_div_of_le (maxSlope_pos ha hp)
    (maxSlope_mono hp h),?_⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [maxSlope]
    exact (one_div_pos.mpr (maxSlope_pos ha hn)).le
  intro n hn
  have h := slope_le (a := a) (show n-1 < n by omega)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add,Nat.sub_add_cancel hn] at h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (maxSlope_pos ha hn),mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp h

end AGrowth
end
end


/-! ## Slope -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {D : ℕ → ℝ}

/-- A monotone upper bound on a_n/n has summable reciprocals. -/
theorem slope_obstruction (ha : ASeq a) (hc : Mild a)
    (hp : ∀ i, 0 < D i) (hm : Monotone D)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*((i:ℝ)+1)*D i) :
    Summable (fun i => 1 / D i) := by
  obtain ⟨K,hK,h⟩ := h
  let d := fun n : ℕ => 1/(K*D (n-1))
  have hw : Weights a d := by
    refine ⟨fun _ => (one_div_pos.mpr (mul_pos hK (hp _))).le,
      fun _ _ _ hmn => one_div_le_one_div_of_le (mul_pos hK (hp _))
        (mul_le_mul_of_nonneg_left (hm (Nat.sub_le_sub_right hmn 1)) hK.le),?_⟩
    intro n hn
    have ht : (((n-1:ℕ):ℝ)+1) = n := by exact_mod_cast Nat.sub_add_cancel hn
    have hu := h (n-1)
    rw [ht] at hu
    unfold d
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (mul_pos hK (hp _))]
    linarith only [hu]
  have hs := weighted_obstruction ha hc hw
  apply (((summable_nat_add_iff 1).mpr hs).mul_left K).congr
  intro n
  dsimp [d]
  have ht := hp n
  field_simp

/-- Monotone summable weights are little-oh of the harmonic weight. -/
lemma vanish {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (hm : Antitone d) (hs : Summable d) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*d n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,ht⟩ := summable_iff_vanishing_norm.mp hs (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop (2*s.sup id + 2)] with n hn
  let v := Ico (n/2) (n+1)
  have hdis : Disjoint v s := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    have hle : i ≤ s.sup id := le_sup (f := id) his
    have hu := (mem_Ico.mp hi).1
    omega
  have hv := ht v hdis
  rw [Real.norm_eq_abs] at hv
  have hu : (v.card:ℝ)*d n ≤ ∑ i ∈ v, d i := by
    calc
      _ = ∑ _i ∈ v, d n := by simp
      _ ≤ _ := sum_le_sum fun _ hi => hm (Nat.le_of_lt_succ (mem_Ico.mp hi).2)
  have hcard : (n:ℝ)+1 ≤ 2*v.card := by
    exact_mod_cast (show n+1 ≤ 2*v.card by unfold v; rw [Nat.card_Ico]; omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (hd n))]
  linarith only [mul_le_mul_of_nonneg_right hcard (hd n),hu,(abs_lt.mp hv).2]

end AGrowth
end
end


/-! ## Weights -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth

/-- A summable decreasing sequence is dominated by another such sequence
by an arbitrarily large factor in the tail, simultaneously for all factors. -/
lemma boost {u : ℕ → ℝ} (hp : ∀ n, 0 < u n) (hm : Antitone u) (hs : Summable u) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Antitone w ∧ Summable w ∧
      ∀ B : ℝ, ∀ᶠ n in atTop, B * u n < w n := by
  let f := fun N n : ℕ => u (max n N)
  have hf : ∀ N n, 0 ≤ f N n := fun _ _ => (hp _).le
  have hle (N n : ℕ) : f N n ≤ u n := hm (le_max_left _ _)
  have hft : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hs
      (fun n => hs.tendsto_atTop_zero.comp (tendsto_atTop_mono (fun N => le_max_right n N)
        tendsto_id)) (Eventually.of_forall (fun N n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf N n)]
          exact hle N n))
    simpa using H
  have hge : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose T ht using fun j : ℕ =>
    (hft.eventually (gt_mem_nhds (show 0 < (1/2:ℝ)^j by positivity))).exists
  let g := fun p : ℕ × ℕ => f (T p.1) p.2
  have hg : 0 ≤ g := fun _ => hf _ _
  have hs1 : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun j =>
      Summable.of_nonneg_of_le (hf (T j)) (hle (T j)) hs,?_⟩
    exact Summable.of_nonneg_of_le (fun j => tsum_nonneg (hf (T j)))
      (fun j => (ht j).le) hge
  let h := fun p : ℕ × ℕ => g (p.2,p.1)
  have hh : 0 ≤ h := fun p => hg (p.2,p.1)
  have hsh : Summable h := hs1.comp_injective (Equiv.prodComm ℕ ℕ).injective
  obtain ⟨hrow,htot⟩ := (summable_prod_of_nonneg hh).mp hsh
  let w := fun n => u n + ∑' j, h (n,j)
  refine ⟨w,fun n => add_pos_of_pos_of_nonneg (hp n) (tsum_nonneg (fun _ => hh _)),?_,
    hs.add htot,?_⟩
  · intro m n hmn
    exact add_le_add (hm hmn) ((hrow n).tsum_le_tsum
      (fun j => hm (max_le_max hmn le_rfl)) (hrow m))
  intro B
  obtain ⟨k,hk⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop ((range k).sup T)] with n hn
  have he : ∑ j ∈ range k, h (n,j) = (k:ℝ)*u n := by
    calc
      _ = ∑ _j ∈ range k, u n := by
        apply sum_congr rfl
        intro j hj
        have ht' : T j ≤ n := (le_sup hj).trans hn
        exact congrArg u (max_eq_left ht')
      _ = _ := by simp
  apply (mul_lt_mul_of_pos_right hk (hp n)).trans_le
  rw [← he]
  exact le_trans ((hrow n).sum_le_tsum _ (fun j _ => hh _)) (le_add_of_nonneg_left (hp _).le)

/-- Pick a nondecreasing sequence of Pell scales with small reciprocal sum
and size negligible even compared to the previous prescribed gap. -/
lemma precision {d : ℕ → ℝ} (hp : ∀ n, 0 < d n) (hm : Monotone d)
    (hs : Summable (fun n => 1 / d n)) :
    ∃ f : ℕ → ℕ, Monotone f ∧
      (∀ s : Finset ℕ, ∑ i ∈ s, 2 / unitP^(f i) < 1) ∧
      Tendsto (fun n => unitP^(f (n+1)) / d n) atTop (𝓝 0) := by
  let u := fun n : ℕ => 1 / d (n-1)
  have hu (n : ℕ) : 0 < u n := one_div_pos.mpr (hp _)
  have hm' : Antitone u := fun _ _ h =>
    one_div_le_one_div_of_le (hp _) (hm (Nat.sub_le_sub_right h _))
  have hs' : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa only [u,Nat.add_sub_cancel] using hs
  obtain ⟨w,hp',ha,hw,hfast⟩ := boost hu hm' hs'
  let L := 1 + 2 * ∑' i, w i
  have hLpos : 0 ≤ ∑' i, w i := tsum_nonneg (fun i => (hp' i).le)
  have hL : 0 < L := by unfold L; positivity
  let Z := fun n => L / w n
  have hl : ∀ n, 1 ≤ Z n := by
    intro n
    apply (one_le_div (hp' n)).mpr
    have hh := hw.le_tsum n (fun i _ => (hp' i).le)
    dsimp [L]
    linarith
  have hmo : Monotone Z := fun _ _ h =>
    div_le_div_of_nonneg_left hL.le (hp' _) (ha h)
  obtain ⟨f,hf,hf'⟩ := power_scale Z hl hmo
  refine ⟨f,hf,?_,?_⟩
  · intro s
    apply lt_of_mul_lt_mul_left _ hL.le
    rw [mul_one, mul_sum]
    calc
      _ ≤ ∑ i ∈ s, 2 * w i := by
        apply sum_le_sum
        intro i _
        have h := (div_le_iff₀ (hp' i)).mp (hf' i).1
        rw [← mul_div_assoc, div_le_iff₀ (pow_pos unitP_pos _)]
        linarith only [h]
      _ = 2 * ∑ i ∈ s, w i := (mul_sum _ _ _).symm
      _ ≤ 2 * ∑' i, w i :=
        mul_le_mul_of_nonneg_left (hw.sum_le_tsum s (fun i _ => (hp' i).le)) (by norm_num)
      _ < _ := by unfold L; linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have H := (tendsto_add_atTop_nat 1).eventually (hfast (7*L/ε))
  filter_upwards [H] with n hn
  change 7*L/ε * u (n+1) < w (n+1) at hn
  simp only [u,Nat.add_sub_cancel] at hn
  have hp1 := hp n
  have hp2 := hp' (n+1)
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (pow_pos unitP_pos _) hp1)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (hf' (n+1)).2 hp1.le)
  dsimp [Z]
  field_simp at hn ⊢
  linarith only [hn]

end AGrowth
end
end


/-! ## Targets -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth

lemma near_target (j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ x k : ℕ, b ≤ x ∧ (x:ℝ) ≤ b+5*unitP^j ∧
      1 ≤ (alpha*x-k)*unitP^j ∧ (alpha*x-k)*unitP^j < 2 := by
  have h1 := alpha_lo
  have h2 := unitP_pos
  let R := 2*alpha*b/unitP^j
  have h0 : 0 ≤ R := by unfold R; positivity
  obtain ⟨x,k,hl,hu,he,hf⟩ := pell_box j h0
  have hr : R*unitP^j = 2*alpha*b := div_mul_cancel₀ _ (pow_pos unitP_pos j).ne'
  rw [hr] at hl
  rw [add_mul,hr] at hu
  have hp : 0 < alpha*x-k := pos_of_mul_pos_left (zero_lt_one.trans_le he)
    (pow_pos unitP_pos _).le
  have hp' := one_le_pow₀ (n := j) unitP_lo.le
  have hlt := (le_mul_of_one_le_right hp.le hp').trans_lt hf
  refine ⟨x,k,?_,?_,he,hf⟩
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*alpha)
    linarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 2*alpha)
  nlinarith only [hu,hlt,hp',mul_le_mul_of_nonneg_right h1 (pow_pos unitP_pos j).le]

/-- Approximate an arbitrary target sequence whose spacings have a
nondecreasing lower bound with summable reciprocals. -/
theorem prescribe {b d : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    (hd : ∀ n, 0 < d n) (hm : Monotone d)
    (hgap : ∀ n, b n + d n ≤ b (n+1)) (hs : Summable (fun n => 1 / d n)) :
    ∃ a : ℕ → ℕ, ASeq a ∧ (∀ n, b n ≤ a n) ∧
      Tendsto (fun n => ((a (n+1):ℝ) - b (n+1)) / d n) atTop (𝓝 0) ∧
      Tendsto (fun n => ((a n:ℝ) - b n) / d n) atTop (𝓝 0) := by
  obtain ⟨f,hf,hsmall,hl⟩ := precision hd hm hs
  let D := fun n => unitP^(f n)
  have hD : Monotone D := fun _ _ h => pow_le_pow_right₀ unitP_lo.le (hf h)
  have h1 (n : ℕ) : 1 ≤ D n := one_le_pow₀ unitP_lo.le
  have h5 : ∀ᶠ n in atTop, 5*D (n+1) < d n := by
    filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/5 by norm_num))] with n hn
    have ht : D (n+1) < 1/5 * d n := (div_lt_iff₀ (hd n)).mp hn
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 h5
  let C := 5*D N
  have hc : 0 < C := by dsimp [C]; linarith [h1 N]
  let T := fun n => b n + (min n N : ℕ)*C
  have hT (n : ℕ) : b n ≤ T n := le_add_of_nonneg_right (by positivity)
  have hstrict (n : ℕ) : T n + 5*D n < T (n+1) := by
    by_cases hh : n < N
    · dsimp [T]
      rw [min_eq_left hh.le, min_eq_left hh, Nat.cast_succ]
      have hl' : 5*D n ≤ C := mul_le_mul_of_nonneg_left (hD hh.le) (by norm_num)
      linarith only [hl',hgap n,hd n]
    have hh' : N ≤ n := by omega
    dsimp [T]
    rw [min_eq_right hh', min_eq_right (by omega)]
    linarith only [hD (Nat.le_succ n), hN n hh', hgap n]
  choose a k hbox using fun i => near_target (f i) ((hb i).trans (hT i))
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro n
    have ht := ((hbox n).2.1.trans_lt (hstrict n)).trans_le (hbox (n+1)).1
    exact_mod_cast ht
  have he : ∀ n, b n ≤ a n := fun n => (hT n).trans (hbox n).1
  refine ⟨a,rotation_free (k := k) ha hD h1 (fun n => (hbox n).2.2.1)
    (fun n => (hbox n).2.2.2) ?_,he,?_⟩
  · intro s
    apply lt_of_le_of_lt _ (hsmall s)
    exact sum_le_sum (fun i _ =>
      ((lt_div_iff₀ (pow_pos unitP_pos _)).mpr (hbox i).2.2.2).le)
  let U := fun n => (N:ℝ)*C*(1/d n) + 5*(D (n+1) / d n)
  have hu : Tendsto U atTop (𝓝 0) := by
    have hu' := (hs.tendsto_atTop_zero.const_mul ((N:ℝ)*C)).add (hl.const_mul 5)
    simpa only [mul_zero,add_zero] using hu'
  have hbound (n i : ℕ) (hi : i ≤ n+1) :
      ((a i:ℝ) - b i) / d n ≤ U n := by
    have hmn : (min i N : ℕ) * C ≤ (N:ℝ)*C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right i N) hc.le
    have hbox' : (a i:ℝ) ≤ b i + (min i N : ℕ)*C + 5*D i := (hbox i).2.1
    have hl' : (a i:ℝ) - b i ≤ (N:ℝ)*C + 5*D (n+1) := by
      linarith only [hbox',hmn,hD hi]
    apply (div_le_div_of_nonneg_right hl' (hd n).le).trans
    dsimp [U]
    exact le_of_eq (by ring)
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => div_nonneg (sub_nonneg.mpr (he _)) (hd n).le) (fun n => hbound n _ le_rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => div_nonneg (sub_nonneg.mpr (he _)) (hd n).le) (fun n => hbound n _ (Nat.le_succ n))

/-- Asymptotic equality of the gaps. There is no slow variation assumption. -/
theorem prescribed_gaps {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hm : Monotone d)
    (hs : Summable (fun n => 1 / d n)) :
    ∃ a : ℕ → ℕ, ASeq a ∧
      Tendsto (fun n => ((a (n+1):ℝ) - a n) / d n) atTop (𝓝 1) := by
  let b := fun n => ∑ i ∈ range n, d i
  have hb (n : ℕ) : 0 ≤ b n := sum_nonneg (fun _ _ => (hd _).le)
  have he (n : ℕ) : b (n+1) = b n + d n := sum_range_succ d n
  obtain ⟨a,ha,_,h1,h2⟩ := prescribe hb hd hm (fun n => (he n).ge) hs
  refine ⟨a,ha,?_⟩
  have ht := (h1.sub h2).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [sub_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  rw [he]
  have h := hd n
  field_simp
  ring

end AGrowth
end
end


/-! ## ProblemI -/

section
open Filter Topology
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {b : ℕ → ℝ}

def Below (a : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*b i

def Tracks (a : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ i, b i ≤ a i) ∧
  Tendsto (fun i : ℕ => ((i:ℝ)+1) * ((a i:ℝ)/b i - 1)) atTop (𝓝 0)

lemma Below.mild (hg : Below a b)
    (hc : ∃ L : ℝ, 0 < L ∧ ∀ i : ℕ, b i ^ 3 ≤ L*((i:ℝ)+1)^7) : Mild a := by
  obtain ⟨L,hL,hl⟩ := hc
  obtain ⟨K,hK,h⟩ := hg
  obtain ⟨J,hJ⟩ := exists_nat_gt (K^3*L)
  have hp : (0:ℝ) < J := lt_trans (by positivity) hJ
  refine ⟨J,by exact_mod_cast hp,fun i => ?_⟩
  have he : (a i:ℝ)^3 ≤ J*((i:ℝ)+1)^7 := by
    calc
      _ ≤ (K*b i)^3 := pow_le_pow_left₀ (by positivity) (h i) _
      _ = K^3*b i^3 := mul_pow _ _ _
      _ ≤ K^3*(L*((i:ℝ)+1)^7) := mul_le_mul_of_nonneg_left (hl _) (by positivity)
      _ = K^3*L*((i:ℝ)+1)^7 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ.le (by positivity)
  exact_mod_cast he

lemma Tracks.below (ht : Tracks a b) (hb : ∀ i, 0 < b i) : Below a b := by
  obtain ⟨B,hB⟩ := ht.2.bddAbove_range
  refine ⟨|B|+1,by positivity,fun i => ?_⟩
  have hx : ((i:ℝ)+1)*((a i:ℝ)/b i-1) ≤ B := hB ⟨i,rfl⟩
  have hn : 0 ≤ (a i:ℝ)/b i-1 := sub_nonneg.mpr ((one_le_div (hb i)).mpr (ht.1 i))
  have H := le_mul_of_one_le_left hn (show 1 ≤ (i:ℝ)+1 by simp)
  apply (div_le_iff₀ (hb i)).mp
  linarith only [hx,H,le_abs_self B]

/-- The construction works for arbitrary positive targets b_i with nondecreasing b_i/(i+1). -/
theorem track_of_summable (hb : ∀ i, 0 < b i)
    (hm : Monotone (fun i => b i / ((i:ℝ)+1)))
    (hs : Summable (fun i : ℕ => ((i:ℝ)+1) / b i)) :
    ∃ a, Standard a ∧ Tracks a b := by
  let D := fun i => b i / ((i:ℝ)+1)
  have hd (i : ℕ) : 0 < D i := div_pos (hb i) (by positivity)
  have he (i : ℕ) : b i = ((i:ℝ)+1)*D i := by
    unfold D
    field_simp
  have hgap (i : ℕ) : b i + D i ≤ b (i+1) := by
    calc
      _ = (((i:ℝ)+1)+1)*D i := by linarith only [he i]
      _ ≤ (((i:ℝ)+1)+1)*D (i+1) := mul_le_mul_of_nonneg_left (hm (Nat.le_succ i)) (by positivity)
      _ = _ := by simpa only [Nat.cast_succ] using (he (i+1)).symm
  have hd' : Summable (fun i => 1 / D i) := by simpa [D,div_div_eq_mul_div] using hs
  obtain ⟨a,ha,hl,_,ht⟩ := prescribe (fun i => (hb i).le) hd hm hgap hd'
  refine ⟨a,standard_iff.mpr ha,hl,?_⟩
  apply ht.congr'
  filter_upwards with i
  dsimp [D]
  have := hb i
  field_simp

/-- Erdős, Problem (I), for all b with nondecreasing b_n/n and b_n = O(n^(7/3)).
The sequence a is subject only to the upper bound and the sum-free condition. -/
theorem problem_I (hb : ∀ i, 0 < b i)
    (hm : Monotone (fun i => b i / ((i:ℝ)+1)))
    (hc : ∃ L : ℝ, 0 < L ∧ ∀ i : ℕ, b i ^ 3 ≤ L*((i:ℝ)+1)^7) :
    (∃ a : ℕ → ℕ, Standard a ∧ ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*b i) ↔
    Summable (fun i : ℕ => ((i:ℝ)+1) / b i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    have ht : Mild a := Below.mild h hc
    obtain ⟨K,hK,h⟩ := h
    have hg : ∀ i, (a i:ℝ) ≤ K*((i:ℝ)+1)*(b i/((i:ℝ)+1)) := by
      intro i
      apply (h i).trans
      exact le_of_eq (by field_simp)
    have hs := slope_obstruction (standard_iff.mp ha) ht
      (fun i => div_pos (hb i) (show (0:ℝ) < (i:ℝ)+1 by positivity)) hm ⟨K,hK,hg⟩
    simpa [div_div_eq_mul_div] using hs
  intro hs
  obtain ⟨a,ha,ht⟩ := track_of_summable hb hm hs
  exact ⟨a,ha,ht.below hb⟩

theorem sharp_problem_I (hb : ∀ i, 0 < b i)
    (hm : Monotone (fun i => b i / ((i:ℝ)+1)))
    (hc : ∃ L : ℝ, 0 < L ∧ ∀ i : ℕ, b i ^ 3 ≤ L*((i:ℝ)+1)^7) :
    (∃ a, Standard a ∧ Tracks a b) ↔ Summable (fun i : ℕ => ((i:ℝ)+1) / b i) := by
  refine ⟨?_,track_of_summable hb hm⟩
  rintro ⟨a,ha,ht⟩
  exact (problem_I hb hm hc).mp ⟨a,ha,ht.below hb⟩

end AGrowth
end
end


/-! ## RootLaw -/

section
open Filter Topology
noncomputable section
namespace AGrowth

variable {a F : ℕ → ℕ}

def rootWeight (a F : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 / Real.sqrt ((a i:ℝ)*F (i+1))

lemma denom_pos (ha : ASeq a) (hp : ∀ n, 0 < n → 0 < F n) (i : ℕ) :
    0 < Real.sqrt ((a i:ℝ)*F (i+1)) := by
  have := ha.pos i
  have := hp (i+1) (Nat.succ_pos i)
  positivity

lemma root_mono (ha : ASeq a) (hm : Monotone F) :
    Monotone (fun i => Real.sqrt ((a i:ℝ)*F (i+1))) := by
  intro i j h
  apply Real.sqrt_le_sqrt
  exact_mod_cast Nat.mul_le_mul (ha.1.monotone h) (hm (Nat.succ_le_succ h))

theorem root_series (ha : ASeq a) (hc : Mild a) (hp : ∀ n, 0 < n → 0 < F n)
    (hm : Monotone F) (hg : Grows a F) : Summable (rootWeight a F) := by
  obtain ⟨K,hK,h⟩ := hg
  apply slope_obstruction ha hc (denom_pos ha hp) (root_mono ha hm)
  refine ⟨K,by positivity,fun i => ?_⟩
  have he : (a i:ℝ) ≤ (K:ℝ)^2*((i:ℝ)+1)^2*F (i+1) := by
    have h1 : K ≤ K^2 := by simpa using Nat.pow_le_pow_right hK (by decide : 1 ≤ 2)
    exact_mod_cast ((h i).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)))
  have hsq : (a i:ℝ)^2 ≤ ((K:ℝ)*((i:ℝ)+1) * Real.sqrt ((a i:ℝ)*F (i+1)))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (a i))]
  exact le_of_sq_le_sq hsq (by positivity)

/-- The lower bound goes to infinity even if the actual sequence has large jumps. -/
theorem lower_law (ha : ASeq a) (hc : Mild a) (hp : ∀ n, 0 < n → 0 < F n)
    (hm : Monotone F) (hg : Grows a F) (B : ℕ) :
    ∀ᶠ i in atTop, B*(i+1)^2 < a i * F (i+1) := by
  have hp' := denom_pos ha hp
  have hmo : Antitone (rootWeight a F) := fun _ _ h =>
    one_div_le_one_div_of_le (hp' _) (root_mono ha hm h)
  have hh := vanish (fun i => (one_div_pos.mpr (hp' i)).le) hmo (root_series ha hc hp hm hg)
  filter_upwards [hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/((B:ℝ)+1) by positivity))] with i hi
  change ((i:ℝ)+1) * (1 / Real.sqrt ((a i:ℝ)*F (i+1))) < 1/((B:ℝ)+1) at hi
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (hp' _) (by positivity),one_mul] at hi
  have ht := pow_lt_pow_left₀ hi (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at ht
  have hb : (B:ℝ) ≤ ((B:ℝ)+1)^2 := by nlinarith
  have hx : (B:ℝ)*((i:ℝ)+1)^2 < (a i:ℝ)*F (i+1) := by
    rw [mul_comm (B:ℝ)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_lt ht
  exact_mod_cast hx

end AGrowth
end
end


/-! ## RealLaw -/

section
open Filter Topology
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {p : ℝ}

def PowerCeiling (a : ℕ → ℕ) (p : ℝ) : Prop :=
  Below a (fun i => ((i:ℝ)+1)^p)

def dual (p : ℝ) : ℝ := p/(p-1)

def slopeExp (p : ℝ) : ℝ := (p-1)/p

lemma ceiling_mild (hp : p ≤ 7/3) (he : PowerCeiling a p) : Mild a := by
  apply Below.mild he
  refine ⟨1,one_pos,fun i => ?_⟩
  rw [one_mul,← Real.rpow_mul_natCast (by positivity : 0 ≤ (i:ℝ)+1)]
  rw [← Real.rpow_natCast ((i:ℝ)+1) 7]
  apply Real.rpow_le_rpow_of_exponent_le (by simp)
  push_cast
  linarith

lemma conjugate_identity (hp : 2 < p) :
    0 < slopeExp p ∧ 0 < dual p ∧ 1/p + slopeExp p = 1 ∧ dual p * slopeExp p = 1 := by
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 < p := by linarith
  unfold slopeExp dual
  exact ⟨by positivity,by positivity,by field_simp; ring,by field_simp⟩

theorem power_series (ha : ASeq a) (hc : Mild a) (hp : 2 < p)
    (he : PowerCeiling a p) : Summable (fun i => 1 / (a i:ℝ) ^ slopeExp p) := by
  obtain ⟨K,hK,h⟩ := he
  obtain ⟨hz,_,hid,_⟩ := conjugate_identity hp
  have hp' : 0 < p := by linarith
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha.pos i
  apply slope_obstruction ha hc (fun i => Real.rpow_pos_of_pos (hpos i) _)
    (fun i j hij => Real.rpow_le_rpow (hpos i).le
      (by exact_mod_cast ha.1.monotone hij) hz.le)
  refine ⟨K^(1/p),by positivity,fun i => ?_⟩
  have ht := Real.rpow_le_rpow (hpos i).le (h i) (show 0 ≤ 1/p by positivity)
  dsimp only at ht
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp'.ne',Real.rpow_one] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos (hpos i) _).le)
  rw [← Real.rpow_add (hpos i),hid,Real.rpow_one]

/-- At the conjugate exponent the quotient tends to infinity, with no doubling assumption. -/
theorem conjugate_law (ha : ASeq a) (hp : 2 < p) (hu : p ≤ 7/3)
    (he : PowerCeiling a p) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ i : ℕ in atTop, B*((i:ℝ)+1)^dual p < (a i:ℝ) := by
  obtain ⟨hz,_,_,hid⟩ := conjugate_identity hp
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha.pos i
  have hm : Antitone (fun i => 1/(a i:ℝ)^slopeExp p) := fun i j h =>
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (hpos i) _)
      (Real.rpow_le_rpow (hpos i).le (by exact_mod_cast ha.1.monotone h) hz.le)
  have ht := vanish (fun i => (one_div_pos.mpr (Real.rpow_pos_of_pos (hpos i) _)).le) hm
    (power_series ha (ceiling_mild hu he) hp he)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/B^slopeExp p by positivity))]
    with i hi
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (Real.rpow_pos_of_pos (hpos i) _)
    (by positivity),one_mul,mul_comm] at hi
  by_contra! hle
  have hr := Real.rpow_le_rpow (hpos i).le hle hz.le
  rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul (by positivity),hid,Real.rpow_one] at hr
  exact hi.not_ge hr

end AGrowth
end
end


/-! ## Lattice -/

section
open Finset
noncomputable section
namespace AGrowth

/-- One-sided errors. The scale is the reciprocal of a desired band width. -/
def Band (θ : ℝ) (x L : ℕ) : Prop :=
  ∃ z : ℤ, 8 ≤ (θ*x-z)*L ∧ (θ*x-z)*L < 16

variable {θ : ℝ} {p q : ℕ}

lemma lift_residue (h : Nat.Coprime p q) (hq : 0 < q) (y : ℤ) :
    ∃ r : ℕ, r < q ∧ ∃ z : ℤ, (p:ℤ)*r = y + q*z := by
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  let v := (y % (q:ℤ)).toNat
  have hv : (v:ℤ) = y % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
  have hvq : v < q := by
    exact_mod_cast (show (v:ℤ) < q by rw [hv]; exact Int.emod_lt_of_pos _ hq')
  obtain ⟨r,hr,he⟩ := Nat.exists_mul_mod_eq_of_coprime v h hq.ne'
  rw [Nat.mod_eq_of_lt hvq] at he
  have he' : (v:ℤ)+(q:ℤ)*(↑(p*r/q:ℕ):ℤ) = (p:ℤ)*r := by
    exact_mod_cast (show v + q*(p*r/q) = p*r by rw [← he,Nat.mod_add_div])
  refine ⟨r,hr,(↑(p*r/q:ℕ):ℤ)-y/q,?_⟩
  rw [hv] at he'
  linarith only [he', Int.emod_add_mul_ediv y (q:ℤ)]

lemma residue_injective {y : ℤ} {i j r : ℕ} (hi : i < q) (hj : j < q)
    (hi' : ∃ z : ℤ, (p:ℤ)*r = y + i + q*z)
    (hj' : ∃ z : ℤ, (p:ℤ)*r = y + j + q*z) : i = j := by
  obtain ⟨z,hz⟩ := hi'
  obtain ⟨w,hw⟩ := hj'
  have hh : (q:ℤ)*(w-z) = (i:ℤ)-j := by linarith
  have he : w-z = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hs := mul_le_mul_of_nonneg_left (show w-z ≤ -1 by omega) (Int.natCast_nonneg q)
      omega
    have hs := mul_le_mul_of_nonneg_left (show 1 ≤ w-z by omega) (Int.natCast_nonneg q)
    omega
  rw [he,mul_zero] at hh
  omega

/-- Given an approximation from below, make a positive band of prescribed size
in every interval of length q. The start of the interval need not be a multiple. -/
lemma lattice_row (h : Nat.Coprime p q) (hq : 0 < q)
    (hlo : 0 ≤ θ*q-p) (hhi : (θ*q-p)*q ≤ 1)
    (B : ℕ) {D L : ℕ} (hd : 0 < D) (hl : 0 < L) (he : D*L ≤ q) (he' : 4*q ≤ 5*(D*L)) :
    ∃ s : Finset ℕ, s.card = D ∧ ∀ x ∈ s, B ≤ x ∧ x < B+q ∧ Band θ x L := by
  let y : ℤ := ⌈10*(D:ℝ) - q*θ*B⌉
  choose r hr hz using fun i : ℕ => lift_residue h hq (y+i)
  have hdq : D ≤ q := (Nat.le_mul_of_pos_right D hl).trans he
  refine ⟨(range D).image (fun i => B+r i),?_,?_⟩
  · rw [card_image_iff.mpr,card_range]
    intro i hi j hj hij
    have hij' : r i = r j := Nat.add_left_cancel hij
    apply residue_injective (p := p) (r := r i) (y := y)
      (lt_of_lt_of_le (mem_range.mp hi) hdq) (lt_of_lt_of_le (mem_range.mp hj) hdq) (hz i)
    rw [hij']
    exact hz j
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz'⟩ := hz i
  have hu : (p:ℝ)*r i = (y:ℝ) + i + q*z := by exact_mod_cast hz'
  refine ⟨by omega,Nat.add_lt_add_left (hr i) B,z,?_⟩
  have hv : 10*(D:ℝ) - q*θ*B ≤ y := Int.le_ceil _
  have hw : (y:ℝ) < 10*(D:ℝ)- q*θ*B + 1 := Int.ceil_lt_add_one _
  have hi' : (i:ℝ) < D := by exact_mod_cast mem_range.mp hi
  have hel : (D:ℝ)*L ≤ q := by exact_mod_cast he
  have hel' : 4*(q:ℝ) ≤ 5*((D:ℝ)*L) := by exact_mod_cast he'
  have hpD : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have hr' : (r i:ℝ) ≤ q := by exact_mod_cast (hr i).le
  have hv' : 0 ≤ (θ*q-p)*r i := mul_nonneg hlo (by positivity)
  have hw' := (mul_le_mul_of_nonneg_left hr' hlo).trans hhi
  have heq : (q:ℝ)*(θ*(B+r i:ℕ)-z) = q*θ*B + y + i + (θ*q-p)*r i := by
    push_cast
    linarith only [hu]
  constructor
  · have hb : 10*(D:ℝ) ≤ q*(θ*(B+r i:ℕ)-z) := by
      linarith only [heq,hv,hv',Nat.cast_nonneg (α := ℝ) i]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q)
    linarith only [hel',mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) L)]
  have hb : (q:ℝ)*(θ*(B+r i:ℕ)-z) < 16*D := by linarith only [heq,hw,hw',hi',hpD]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ q)
  linarith only [hel,mul_lt_mul_of_pos_right hb (by positivity : (0:ℝ) < L)]

lemma lattice_run (h : Nat.Coprime p q) (hq : 0 < q)
    (hlo : 0 ≤ θ*q-p) (hhi : (θ*q-p)*q ≤ 1)
    {L t A : ℕ} (ha : 0 < A) (hl : 0 < L) (hd : L ∣ A) (he : A ∣ t*L)
    (h1 : A ≤ q) (h2 : 4*q ≤ 5*A) :
    ∃ s : Finset ℕ, s.card = t ∧ ∀ x ∈ s, t*L ≤ x ∧ x < 3*(t*L) ∧ Band θ x L := by
  classical
  let D := A/L
  let J := t*L/A
  have heD : A = D * L := (Nat.div_mul_cancel hd).symm
  have heJ : J*A = t*L := Nat.div_mul_cancel he
  have hD : 0 < D := Nat.div_pos (Nat.le_of_dvd ha hd) hl
  have hx : J*D = t := Nat.eq_of_mul_eq_mul_right hl (by rw [mul_assoc,← heD,heJ])
  choose S hs hS using fun j : ℕ => lattice_row h hq hlo hhi (t*L+j*q) hD hl (heD ▸ h1) (by rw [← heD]; exact h2)
  have dis (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro x hi hj
    have hu := (hS _ _ hi).2.1
    have hv := (hS _ _ hj).1
    have hh := Nat.mul_le_mul_right q hij
    rw [Nat.succ_mul] at hh
    omega
  refine ⟨(range J).biUnion S,?_,?_⟩
  · have hpair : (↑(range J) : Set ℕ).PairwiseDisjoint S := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h'|h'
      · exact dis _ _ h'
      exact (dis _ _ h').symm
    rw [card_biUnion hpair]
    simp only [hs,sum_const,card_range,smul_eq_mul,hx]
  intro x hi
  obtain ⟨j,hj,hjx⟩ := mem_biUnion.mp hi
  have hu := Nat.mul_le_mul_right q (mem_range.mp hj)
  rw [Nat.succ_mul] at hu
  have hjq : J*q ≤ 2*(t*L) := by
    rw [← heJ, mul_left_comm 2]
    exact Nat.mul_le_mul_left J (by omega)
  obtain ⟨hb,hc,hh⟩ := hS _ _ hjx
  exact ⟨by omega,by omega,hh⟩

/-- An ordered selection from a regular block. -/
lemma ordered_run (h : Nat.Coprime p q) (hq : 0 < q)
    (hlo : 0 ≤ θ*q-p) (hhi : (θ*q-p)*q ≤ 1)
    {L t A : ℕ} (ha : 0 < A) (hl : 0 < L) (hd : L ∣ A) (he : A ∣ t*L)
    (h1 : A ≤ q) (h2 : 4*q ≤ 5*A) :
    ∃ f : ℕ → ℕ,
      (∀ i < t, t*L ≤ f i ∧ f i < 3*(t*L) ∧ Band θ (f i) L) ∧
      (∀ i j, i < j → j < t → f i < f j) := by
  obtain ⟨s,hs,hS⟩ := lattice_run h hq hlo hhi ha hl hd he h1 h2
  let f := fun i : ℕ => if hi : i < t then s.orderEmbOfFin hs ⟨i,hi⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    unfold f
    rw [dif_pos hi]
    exact hS _ (orderEmbOfFin_mem _ _ _)
  intro i j hij hj
  unfold f
  rw [dif_pos (hij.trans hj),dif_pos hj]
  exact (s.orderEmbOfFin hs).strictMono (show (⟨i,hij.trans hj⟩ : Fin t) < ⟨j,hj⟩ from hij)

end AGrowth
end
end


/-! ## Radix -/

section
open Finset
noncomputable section
namespace AGrowth

lemma next_fraction {p q : ℕ} (h : Nat.Coprime p q) (hq : 0 < q) (B : ℕ) :
    ∃ p' q' : ℕ, Nat.Coprime p' q' ∧ B ≤ q' ∧ q' < B+q ∧ p' * q = p * q' + 1 := by
  obtain ⟨r,hr,z,hz⟩ := lift_residue h hq (-1-(p:ℤ)*B)
  have h1 : z*q = (p:ℤ)*(B+r:ℕ)+1 := by push_cast; linarith only [hz]
  have h2 : (0:ℤ) ≤ z := by
    apply nonneg_of_mul_nonneg_left _ (show (0:ℤ) < q by exact_mod_cast hq)
    rw [h1]
    positivity
  have he : z.toNat*q = p*(B+r)+1 := by
    have h3 : (z.toNat:ℤ)*q = (p:ℤ)*(B+r:ℕ)+1 := by rw [Int.toNat_of_nonneg h2,h1]
    exact_mod_cast h3
  refine ⟨z.toNat,B+r,?_,by omega,by omega,he⟩
  unfold Nat.Coprime
  apply Nat.eq_one_of_dvd_one
  have hd := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left z.toNat (B+r)) q
  rw [he] at hd
  exact (Nat.dvd_add_iff_right
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right z.toNat (B+r)) p)).mpr hd

structure ApproxGrid (A : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < A j
  jump : ∀ j, 16*A j ≤ A (j+1)

def Matched (A : ℕ → ℕ) (j : ℕ) (v : ℕ × ℕ) : Prop :=
  Nat.Coprime v.1 v.2 ∧ A j ≤ v.2 ∧ 4*v.2 ≤ 5*A j

variable {A : ℕ → ℕ}

lemma ApproxGrid.pairs (hg : ApproxGrid A) :
    ∃ p q : ℕ → ℕ, (∀ j, Matched A j (p j,q j)) ∧
      ∀ j, p (j+1)*q j = p j*q (j+1)+1 := by
  have h (j : ℕ) (v : ℕ × ℕ) :
      ∃ w : ℕ × ℕ, Matched A j v →
        Matched A (j+1) w ∧ w.1*v.2 = v.1*w.2+1 := by
    by_cases hv : Matched A j v
    · obtain ⟨p,q,hc,hl,hu,he⟩ := next_fraction hv.1 ((hg.pos j).trans_le hv.2.1) (A (j+1))
      refine ⟨(p,q),fun _ => ⟨⟨hc,hl,?_⟩,he⟩⟩
      dsimp
      have := hg.jump j
      have := hv.2.2
      omega
    exact ⟨(0,0),fun h' => (hv h').elim⟩
  choose f hf using h
  let V : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1,A 0) f
  have hV (j : ℕ) : Matched A j (V j) := by
    induction j with
    | zero =>
      change Matched A 0 (1,A 0)
      exact ⟨Nat.coprime_one_left _,le_rfl,by dsimp; omega⟩
    | succ j ih => exact (hf j (V j) ih).1
  exact ⟨fun j => (V j).1,fun j => (V j).2,hV,fun j => (hf j _ (hV j)).2⟩

private lemma spread_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : 4*x ≤ y) (z : ℝ) (hz : 0 < z) :
    4/(3*(z*y)) ≤ 1/(3*(x*z)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hz.le]

lemma ApproxGrid.realize (hg : ApproxGrid A) :
    ∃ θ : ℝ, ∀ j, ∃ p q : ℕ, Matched A j (p,q) ∧
      4/5 ≤ (θ*q-p)*A (j+1) ∧ (θ*q-p)*A (j+1) ≤ 4/3 := by
  obtain ⟨p,q,hm,he⟩ := hg.pairs
  have hq (j : ℕ) : 0 < q j := (hg.pos j).trans_le (hm j).2.1
  have hq' (j : ℕ) : (0:ℝ) < q j := by exact_mod_cast hq j
  have hA (j : ℕ) : (0:ℝ) < A j := by exact_mod_cast hg.pos j
  have h4 (j : ℕ) : 4*q j ≤ q (j+1) := by
    have h1 : 4*q j ≤ 5*A j := (hm j).2.2
    have h2 : A (j+1) ≤ q (j+1) := (hm (j+1)).2.1
    have := hg.jump j
    omega
  let a := fun j => (p j:ℝ)/q j
  let b := fun j => a j+4/(3*((q j:ℝ)*q (j+1)))
  have step (j : ℕ) : a (j+1) = a j + 1/((q j:ℝ)*q (j+1)) := by
    have he' : (p (j+1):ℝ)*q j = (p j:ℝ)*q (j+1)+1 := by exact_mod_cast he j
    dsimp [a]
    have := hq' j
    have := hq' (j+1)
    field_simp
    linarith only [he']
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro j
    rw [step]
    exact le_add_of_nonneg_right (by positivity)
  have hb : Antitone b := by
    apply antitone_nat_of_succ_le
    intro j
    have h4' : 4*(q j:ℝ) ≤ q (j+1+1) := by
      exact_mod_cast (show 4*q j ≤ q (j+1+1) by have := h4 j; have := h4 (j+1); omega)
    have h := spread_real (hq' j) (hq' (j+1+1)) h4' _ (hq' (j+1))
    dsimp [b]
    rw [step]
    rw [show 4/(3*((q j:ℝ)*q (j+1))) =
      1/((q j:ℝ)*q (j+1))+1/(3*((q j:ℝ)*q (j+1))) by ring]
    linarith only [h]
  have hbound (i j : ℕ) : a i ≤ b j := by
    have hmid : a (max i j) ≤ b (max i j) := le_add_of_nonneg_right (by positivity)
    exact (ha (le_max_left _ _)).trans (hmid.trans (hb (le_max_right _ _)))
  let θ := sSup (Set.range a)
  have hθ (j : ℕ) : a (j+1) ≤ θ ∧ θ ≤ b j := by
    have hu : ∀ z ∈ Set.range a, z ≤ b j := by
      rintro _ ⟨i,rfl⟩
      exact hbound i j
    exact ⟨le_csSup ⟨b j,hu⟩ ⟨j+1,rfl⟩,csSup_le (Set.range_nonempty _) hu⟩
  refine ⟨θ,fun j => ⟨p j,q j,hm j,?_⟩⟩
  have hx : (0:ℝ) < q j := hq' _
  have hy : (0:ℝ) < q (j+1) := hq' _
  have hz := hA (j+1)
  obtain ⟨h1,h2⟩ := hθ j
  rw [step] at h1
  dsimp [a,b] at h1 h2
  have hv : (A (j+1):ℝ) ≤ q (j+1) := by
    exact_mod_cast (show A (j+1) ≤ q (j+1) from (hm _).2.1)
  have hu : 4*(q (j+1):ℝ) ≤ 5*A (j+1) := by
    exact_mod_cast (show 4*q (j+1) ≤ 5*A (j+1) from (hm _).2.2)
  field_simp at h1 h2
  have h3 : 1 ≤ (θ*q j-p j)*q (j+1) := by linarith only [h1]
  have h4' : 3*((θ*q j-p j)*q (j+1)) ≤ 4 := by linarith only [h2]
  have hn : 0 ≤ θ*q j-p j :=
    nonneg_of_mul_nonneg_left (zero_le_one.trans h3) hy
  constructor
  · linarith only [h3,mul_le_mul_of_nonneg_left hu hn]
  linarith only [h4',mul_le_mul_of_nonneg_left hv hn]

end AGrowth
end
end


/-! ## Bands -/

section
open Finset
noncomputable section
namespace AGrowth

lemma band_free {θ : ℝ} {a L : ℕ → ℕ} (ha : StrictMono a)
    (hp : ∀ i, 0 < a i) (hm : Monotone L) (hl : ∀ i, 8 ≤ L i)
    (hb : ∀ i, Band θ (a i) (L i))
    (hs : ∀ s : Finset ℕ, ∑ i ∈ s, 16/(L i:ℝ) < 1) : ASeq a := by
  choose k hk using hb
  have hpos (i : ℕ) : (8:ℝ) ≤ L i := by exact_mod_cast hl i
  refine rotation_int (β := θ) (k := k) (D := fun i => (L i:ℝ)/8) hp ha
    (fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast hm h) (by norm_num))
    (fun i => by linarith only [hpos i]) (fun i => by linarith only [(hk i).1])
    (fun i => by linarith only [(hk i).2]) ?_
  intro s
  apply lt_of_le_of_lt _ (hs s)
  apply sum_le_sum
  intro i _
  exact (le_div_iff₀ (by linarith [hpos i] : (0:ℝ) < L i)).mpr (hk i).2.le

structure GoodScale (θ : ℝ) (A N H : ℕ) where
  p : ℕ
  q : ℕ
  cop : Nat.Coprime p q
  low : A ≤ q
  high : 4*q ≤ 5*A
  qpos : 0 < q
  positive : 0 ≤ θ*q-p
  tiny : (θ*q-p)*q ≤ 1
  lo : 4/5 ≤ (θ*q-p)*((N:ℝ)^2*H)
  hi : (θ*q-p)*((N:ℝ)^2*H) ≤ 4/3

lemma make_scales (A N H : ℕ → ℕ) (hg : ApproxGrid A)
    (he : ∀ j, A (j+1) = N j ^ 2 * H j) :
    ∃ θ : ℝ, Nonempty (∀ j, GoodScale θ (A j) (N j) (H j)) := by
  obtain ⟨θ,hθ⟩ := hg.realize
  choose p q hm ht using hθ
  refine ⟨θ,⟨fun j => ?_⟩⟩
  obtain ⟨hh,hl,hu⟩ := (show Nat.Coprime (p j) (q j) ∧ A j ≤ q j ∧
    4*q j ≤ 5*A j from hm j)
  have hpos : (0:ℝ) < A (j+1) := by exact_mod_cast hg.pos _
  obtain ⟨h1,h2⟩ := ht j
  have h0 : 0 ≤ θ*q j-p j :=
    nonneg_of_mul_nonneg_left (by linarith only [h1]) hpos
  have hj : 2*(q j:ℝ) ≤ A (j+1) := by
    exact_mod_cast (show 2*q j ≤ A (j+1) by have := hg.jump j; omega)
  have htiny : (θ*q j-p j)*q j ≤ 1 := by
    linarith only [h2,mul_le_mul_of_nonneg_left hj h0]
  rw [he] at h1 h2
  push_cast at h1 h2
  exact ⟨p j,q j,hh,hl,hu,(hg.pos j).trans_le hl,h0,htiny,h1,h2⟩

variable {θ : ℝ} {A N H : ℕ}

def GoodScale.cluster (g : GoodScale θ A N H) (n : ℕ) := (10*N+n)*g.q

lemma GoodScale.cluster_bounds (g : GoodScale θ A N H) {n : ℕ} (hn : n < N) :
    10*A*N ≤ g.cluster n ∧ g.cluster n < 14*A*N ∧ Band θ (g.cluster n) (N*H) := by
  have hN : 0 < N := by omega
  have hu : 10*N+n < 11*N := by omega
  have hi := Nat.mul_lt_mul_of_pos_right hu g.qpos
  have hlo := Nat.mul_le_mul (show 10*N ≤ 10*N+n by omega) g.low
  have hhi := Nat.mul_le_mul_left N g.high
  unfold GoodScale.cluster
  refine ⟨by nlinarith only [hlo],by nlinarith only [hi,hhi],?_⟩
  refine ⟨((10*N+n:ℕ):ℤ)*g.p,?_⟩
  push_cast
  have h1 : 10*(N:ℝ) ≤ 10*N+n := by simp
  have h2 : 10*(N:ℝ)+n ≤ 11*N := by exact_mod_cast hu.le
  have h0 : 0 ≤ (θ*g.q-g.p)*((N:ℝ)*H) := mul_nonneg g.positive (by positivity)
  constructor
  · linarith only [g.lo,mul_le_mul_of_nonneg_right h1 h0]
  linarith only [g.hi,mul_le_mul_of_nonneg_right h2 h0]

end AGrowth
end
end


/-! ## Flexible -/

section
section
open Filter Finset
noncomputable section
namespace AGrowth

def h (j : ℕ) := 10+3*j
def height (j : ℕ) := 2^h j

structure Schedule where
  x : ℕ → ℕ
  y : ℕ → ℕ
  z : ℕ → ℕ
  start : x 0 = z 0
  initial : 10 ≤ z 0
  up : Monotone z
  step : ∀ j, z (j+1) ≤ 2*z j
  low : ∀ j, x j ≤ y j
  high : ∀ j, 3*y j ≤ 4*x j
  advance : ∀ j, x (j+1) = 2*y j + z j

lemma h_mono : Monotone h := fun _ _ hij => by unfold h; omega

lemma height_mono : Monotone height := fun _ _ hij =>
  Nat.pow_le_pow_right (by decide) (h_mono hij)

lemma height_id (j : ℕ) : height j = 1024*8^j := by
  unfold height h
  rw [pow_add,pow_mul]
  rfl

lemma height_min (j : ℕ) : 1024 ≤ height j := (height_mono (Nat.zero_le j) : height 0 ≤ _)
lemma height_pos (j : ℕ) : 0 < height j := lt_of_lt_of_le (by decide) (height_min j)

lemma pow_mono {m n : ℕ} (h : m ≤ n) : (2:ℕ)^m ≤ 2^n :=
  Nat.pow_le_pow_right (by decide) h

lemma pow_dvd {x y : ℕ} (h : 2^x ≤ (2:ℕ)^y) : 2^x ∣ (2:ℕ)^y :=
  pow_dvd_pow _ ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp h)

def dy (n : ℕ) := 2^(Nat.log 2 n)
lemma dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity
lemma dy_le {n : ℕ} (hn : 0 < n) : dy n ≤ n := Nat.pow_log_le_self 2 hn.ne'
lemma dy_gt (n : ℕ) : n < 2*dy n := by
  rw [dy,←pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _
lemma dy_mono : Monotone dy := fun _ _ h => pow_mono (Nat.log_mono_right h)
lemma dy_pow (n : ℕ) : dy (2^n) = 2^n := by
  unfold dy
  rw [Nat.log_pow (by decide : 1 < 2)]
lemma dy_twice {m n : ℕ} (hh : dy m < dy n) : 2*dy m ≤ dy n := by
  unfold dy at *
  rw [←pow_succ']
  exact pow_mono ((pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp hh)

namespace Schedule
variable (s : Schedule)

def H (j : ℕ) := 2^s.z j
lemma H_mono : Monotone s.H := fun _ _ hle => pow_mono (s.up hle)
lemma H_min (j : ℕ) : 1024 ≤ s.H j := pow_mono (s.initial.trans (s.up (Nat.zero_le j)))
lemma H_pos (j : ℕ) : 0 < s.H j := by unfold H; positivity

def A (j : ℕ) := 2^(s.x j)
def N (j : ℕ) := 2^(s.y j)

lemma apos (j : ℕ) : 0 < s.A j := by unfold A; positivity
lemma npos (j : ℕ) : 0 < s.N j := by unfold N; positivity
lemma an (j : ℕ) : s.A j ≤ s.N j := pow_mono (s.low _)
lemma grow (j : ℕ) : s.A (j+1) = s.N j ^ 2 * s.H j := by
  unfold A N H
  rw [s.advance,pow_add,mul_comm 2 (s.y j),pow_mul]

lemma min_x (j : ℕ) : s.z j ≤ s.x j := by
  induction j with
  | zero => rw [s.start]
  | succ j ih =>
    rw [s.advance]
    have := s.low j
    have := s.step j
    omega

lemma x_doubles (j : ℕ) : 2*s.x j ≤ s.x (j+1) := by
  rw [s.advance]
  have := s.low j
  omega

lemma x_exp (j : ℕ) : 10*2^j ≤ s.x j := by
  induction j with
  | zero => simpa [s.start] using s.initial
  | succ j ih =>
    rw [pow_succ]
    have := s.x_doubles j
    omega

lemma ym (hh : s.z = h) (j : ℕ) : s.y j + 1 ≤ 14*4^j := by
  induction j with
  | zero =>
    have h0 : s.x 0 = 10 := by rw [s.start,hh]; rfl
    have := s.high 0
    omega
  | succ j ih =>
    rw [pow_succ]
    have := s.high (j+1)
    have := s.advance j
    have := s.min_x j
    have := s.low j
    omega

lemma grid_data : ApproxGrid s.A := by
  refine ⟨s.apos,fun j => ?_⟩
  rw [s.grow,mul_comm (s.N j ^ 2)]
  exact Nat.mul_le_mul (by have := s.H_min j; omega)
    ((s.an j).trans (by simpa using Nat.pow_le_pow_right (s.npos j) (by decide : 1 ≤ 2)))

lemma nstrict : StrictMono s.N := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ)))
  have := s.low (j+1)
  have := s.advance j
  have := s.initial.trans (s.up (Nat.zero_le j))
  omega

lemma exists_level (n : ℕ) : ∃ j, n < s.N j :=
  (s.nstrict.tendsto_atTop.eventually (eventually_gt_atTop n)).exists

def level (n : ℕ) : ℕ := Nat.find (s.exists_level n)

lemma at_level (n : ℕ) : n < s.N (s.level n) := Nat.find_spec (s.exists_level n)
lemma before {j n : ℕ} (hj : j < s.level n) : s.N j ≤ n :=
  le_of_not_gt (Nat.find_min (s.exists_level n) hj)

lemma index_eq {n j : ℕ} (hn : n < s.N j)
    (hl : ∀ i < j, s.N i ≤ n) : s.level n = j := by
  apply le_antisymm (Nat.find_min' (s.exists_level n) hn)
  by_contra! hh
  exact (s.at_level n).not_ge (hl _ hh)

lemma level_mono : Monotone s.level := fun m n hmn =>
  Nat.find_min' (s.exists_level m) (lt_of_le_of_lt hmn (s.at_level n))

lemma regular_floor {n j : ℕ} (hj : s.level n = j) (hl : dy n * s.H j < s.A j) :
    s.A j ≤ dy n * (dy n * s.H j) := by
  cases j with
  | zero =>
    have h1 := Nat.le_mul_of_pos_left (s.H 0) (dy_pos n)
    rw [A,s.start] at hl
    exact (hl.not_ge h1).elim
  | succ j =>
    have hn := s.before (show j < s.level n by omega)
    have hh : s.N j ≤ dy n := by
      have := dy_mono hn
      rwa [N,dy_pow] at this
    rw [s.grow,← mul_assoc (dy n),← sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hh _) (s.H_mono (Nat.le_succ j))

lemma dy_under (n : ℕ) : dy n ≤ s.N (s.level n) := by
  apply le_trans (dy_mono (s.at_level n).le)
  rw [N,dy_pow]

lemma nonzero_regular {n : ℕ} (hr : dy n * s.H (s.level n) < s.A (s.level n)) :
    0 < n := by
  by_contra! h0
  have he : s.level n = 0 := s.index_eq (by have := s.npos 0; omega) (by omega)
  have h1 := Nat.le_mul_of_pos_left (s.H 0) (dy_pos n)
  rw [he,A,s.start] at hr
  exact hr.not_ge h1

def width (j n : ℕ) := if dy n * s.H j < s.A j then dy n else s.N j
def scale (n : ℕ) := s.width (s.level n) n * s.H (s.level n)

lemma width_lower (n : ℕ) : dy n ≤ s.width (s.level n) n := by
  unfold width
  split_ifs
  · exact le_rfl
  exact s.dy_under n

lemma width_upper (n : ℕ) : s.width (s.level n) n ≤ s.N (s.level n) := by
  unfold width
  split_ifs
  · exact s.dy_under n
  exact le_rfl

lemma width_mono {m n : ℕ} (h : m ≤ n) :
    s.width (s.level m) m ≤ s.width (s.level n) n := by
  have hj := s.level_mono h
  rcases lt_or_eq_of_le hj with hlt|he
  · apply (s.width_upper m).trans
    apply le_trans _ (s.width_lower n)
    have ht := dy_mono (s.before hlt)
    rwa [N,dy_pow] at ht
  rw [he]
  have ht := dy_mono h
  have hc := Nat.mul_le_mul_right (s.H (s.level n)) ht
  unfold width
  split_ifs
  · exact ht
  · exact ht.trans (s.dy_under n)
  · omega
  exact le_rfl

lemma scale_mono : Monotone s.scale := fun _ _ h =>
  Nat.mul_le_mul (s.width_mono h) (s.H_mono (s.level_mono h))

lemma scale_min (n : ℕ) : 8 ≤ s.scale n := by
  have ht := (dy_pos n).trans_le (s.width_lower n)
  apply le_trans _ (Nat.le_mul_of_pos_left _ ht)
  have := s.H_min (s.level n)
  omega

lemma a_strict : StrictMono s.A := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := s.grid_data.jump j
  have := s.apos j
  omega

end Schedule
end AGrowth
end
end

section
open Finset
noncomputable section
namespace AGrowth.Schedule

variable (s : Schedule)

/-- A regular block or a cluster near a multiple of the nominal denominator. -/
def Slot (j t x : ℕ) : Prop :=
  if t * s.H j < s.A j then
    t * (t * s.H j) ≤ x ∧ x < 3 * (t * (t * s.H j))
  else
    10*s.A j*s.N j ≤ x ∧ x < 14*s.A j*s.N j

def Placed (a : ℕ → ℕ) : Prop := ∀ n, s.Slot (s.level n) (dy n) (a n)

lemma boundaries {a : ℕ → ℕ} (ha : s.Placed a) (n : ℕ) :
    s.A (s.level n) ≤ a n ∧ a n < s.A (s.level n+1) := by
  let j := s.level n
  have h0 := ha n
  change s.Slot j (dy n) (a n) at h0
  have h1 : 3*s.A j*s.N j ≤ 14*s.A j*s.N j :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h2 : 14*s.A j*s.N j ≤ s.A (j+1) := by
    rw [s.grow]
    calc
      _ ≤ 14*s.N j*s.N j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (s.an j))
      _ = s.N j ^ 2 * 14 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by have := s.H_min j; omega)
  unfold Slot at h0
  split_ifs at h0 with h
  · refine ⟨(s.regular_floor (j := j) rfl h).trans h0.1,?_⟩
    apply h0.2.trans_le
    apply le_trans _ (h1.trans h2)
    rw [mul_assoc,mul_comm (s.A j)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (s.dy_under n) h.le)
  have hn := s.npos j
  have hh : s.A j ≤ 10*s.A j*s.N j :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10)).trans (Nat.le_mul_of_pos_right _ hn)
  exact ⟨hh.trans h0.1,h0.2.trans_le h2⟩

lemma ordered {a : ℕ → ℕ} (ha : s.Placed a)
    (hr : ∀ m n, m < n → s.level m = s.level n → dy m = dy n → a m < a n)
    (hb : ∀ m n, m < n → s.level m = s.level n →
      s.A (s.level m) ≤ dy m*s.H (s.level m) → a m < a n) : StrictMono a := by
  intro m n h
  rcases lt_or_eq_of_le (s.level_mono h.le) with hl|hl
  · exact (s.boundaries ha m).2.trans_le
      ((s.a_strict.monotone hl).trans (s.boundaries ha n).1)
  rcases lt_or_eq_of_le (dy_mono h.le) with hd|hd
  case inr => exact hr m n h hl hd
  have hm := ha m
  have hn := ha n
  by_cases h0 : dy m*s.H (s.level m) < s.A (s.level m)
  swap
  · exact hb m n h hl (le_of_not_gt h0)
  rw [Slot,if_pos h0,hl] at hm
  rw [hl] at h0
  apply hm.2.trans_le
  unfold Slot at hn
  split_ifs at hn with h'
  · apply le_trans _ hn.1
    have hh := dy_twice hd
    calc
      _ ≤ 4*(dy m*(dy m*s.H (s.level n))) := Nat.mul_le_mul_right _ (by decide)
      _ = (2*dy m)*((2*dy m)*s.H (s.level n)) := by ring
      _ ≤ _ := Nat.mul_le_mul hh (Nat.mul_le_mul_right _ hh)
  apply le_trans _ hn.1
  calc
    _ ≤ 3*(s.N (s.level n)*s.A (s.level n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (hd.le.trans (s.dy_under n)) h0.le)
    _ = 3*s.A (s.level n)*s.N (s.level n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

lemma regular_family {θ : ℝ} (g : ∀ j, GoodScale θ (s.A j) (s.N j) (s.H j))
    (j k : ℕ) :
    ∃ f : ℕ → ℕ, let t := 2^k
      t*s.H j < s.A j → s.A j ≤ t*(t*s.H j) →
      (∀ i < t, s.Slot j t (f i) ∧ Band θ (f i) (t*s.H j)) ∧
      (∀ i l, i < l → l < t → f i < f l) := by
  let t := (2:ℕ)^k
  dsimp only
  by_cases hd : t * s.H j < s.A j
  swap
  · exact ⟨fun _ => 0,fun h => (hd h).elim⟩
  by_cases he : s.A j ≤ t*(t*s.H j)
  swap
  · exact ⟨fun _ => 0,fun _ h => (he h).elim⟩
  have hd' : t*s.H j ∣ s.A j := by
    have hl := hd.le
    unfold t H A at *
    rw [← pow_add] at hl ⊢
    exact pow_dvd hl
  have he' : s.A j ∣ t*(t*s.H j) := by
    unfold t H A at *
    rw [← pow_add,← pow_add] at he ⊢
    exact pow_dvd he
  obtain ⟨f,hf,hf'⟩ := ordered_run (g j).cop (g j).qpos (g j).positive (g j).tiny
    (s.apos j) (Nat.mul_pos (pow_pos (by decide) k) (s.H_pos j)) hd' he'
    (g j).low (g j).high
  refine ⟨f,fun _ _ => ⟨fun i hi => ?_,hf'⟩⟩
  obtain ⟨hl,hu,hb⟩ := hf i hi
  exact ⟨by rw [Slot,if_pos hd]; exact ⟨hl,hu⟩,hb⟩

theorem place_grid : ∃ θ : ℝ, Nonempty (∀ j, GoodScale θ (s.A j) (s.N j) (s.H j)) ∧ ∃ a : ℕ → ℕ, s.Placed a ∧ StrictMono a ∧
    ∀ n, Band θ (a n) (s.scale n) := by
  obtain ⟨θ,⟨g⟩⟩ := make_scales s.A s.N s.H s.grid_data s.grow
  choose f hf using s.regular_family g
  let a := fun n => if dy n * s.H (s.level n) < s.A (s.level n)
    then f (s.level n) (Nat.log 2 n) (n-dy n) else (g (s.level n)).cluster n
  have he (n : ℕ) : s.Slot (s.level n) (dy n) (a n) ∧ Band θ (a n) (s.scale n) := by
    by_cases hr : dy n * s.H (s.level n) < s.A (s.level n)
    · have hh := dy_gt n
      have ht := (hf (s.level n) (Nat.log 2 n) hr (s.regular_floor rfl hr)).1 (n-dy n)
        (show n-dy n < dy n by have := dy_pos n; omega)
      dsimp only [a,scale,width]
      rw [if_pos hr,if_pos hr]
      exact ht
    have ht := (g _).cluster_bounds (s.at_level n)
    dsimp only [a,scale,width]
    rw [if_neg hr,if_neg hr,Slot,if_neg hr]
    exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩
  have ha : s.Placed a := fun n => (he n).1
  have hcluster (m n : ℕ) (hmn : m < n) (hl : s.level m = s.level n)
      (hb : s.A (s.level m) ≤ dy m * s.H (s.level m)) : a m < a n := by
    have hb' : s.A (s.level n) ≤ dy n * s.H (s.level n) := by
      rw [hl] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (dy_mono hmn.le))
    dsimp [a]
    rw [if_neg hb.not_gt,if_neg hb'.not_gt,hl]
    exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hmn _) (g _).qpos
  refine ⟨θ,⟨g⟩,a,ha,s.ordered ha ?_ hcluster,fun n => (he n).2⟩
  intro m n hmn hl hd
  by_cases hr : dy m * s.H (s.level m) < s.A (s.level m)
  swap
  · exact hcluster m n hmn hl (le_of_not_gt hr)
  have hp := dy_le (s.nonzero_regular hr)
  have heq : Nat.log 2 m = Nat.log 2 n :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hd
  have hr' := hr
  rw [hl,hd] at hr'
  dsimp only [a]
  rw [if_pos hr,if_pos hr',hl,heq,hd]
  have := dy_gt n
  exact (hf (s.level n) (Nat.log 2 n) hr' (s.regular_floor rfl hr')).2
    (m-dy n) (n-dy n) (by omega) (show n-dy n < dy n by omega)

theorem place : ∃ θ : ℝ, ∃ a : ℕ → ℕ, s.Placed a ∧ StrictMono a ∧
    ∀ n, Band θ (a n) (s.scale n) := by
  obtain ⟨θ,_,h⟩ := s.place_grid
  exact ⟨θ,h⟩

end AGrowth.Schedule
end
end

section
open Finset
noncomputable section
namespace AGrowth

lemma dy_sum (k : ℕ) :
    ∑ n ∈ range (2^k), 1/(dy n:ℝ) ≤ (k:ℝ)+1 := by
  induction k with
  | zero => simp [dy]
  | succ k ih =>
    have hle : (2:ℕ)^k ≤ 2^(k+1) := pow_mono (Nat.le_succ k)
    rw [← sum_range_add_sum_Ico _ hle,Nat.cast_succ]
    apply add_le_add ih
    calc
      _ ≤ ∑ _n ∈ Ico (2^k) (2^(k+1)), 1/(2:ℝ)^k := by
        apply sum_le_sum
        intro n hn
        have h : 2^k ≤ dy n := by
          have := dy_mono (mem_Ico.mp hn).1
          rwa [dy_pow] at this
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,pow_succ 2 k]
        rw [show (2:ℕ)^k*2 - 2^k = 2^k by omega]
        push_cast
        field_simp

namespace Schedule
variable (s : Schedule)

lemma level_cost (v : Finset ℕ) (j : ℕ) :
    ∑ n ∈ v.filter (fun n => s.level n = j), 16/(s.scale n:ℝ) ≤ 16/(s.H j:ℝ) * ((s.y j:ℝ)+1) := by
  let P := v.filter (fun n => s.level n = j)
  have hs : P ⊆ range (2^(s.y j)) := by
    intro n hn
    have ht := s.at_level n
    rw [(mem_filter.mp hn).2] at ht
    exact mem_range.mpr ht
  have hh : (0:ℝ) < s.H j := by exact_mod_cast s.H_pos j
  calc
    _ ≤ ∑ n ∈ P, 16/(s.H j:ℝ) * (1/(dy n:ℝ)) := by
      apply sum_le_sum
      intro n hn
      have h : j = s.level n := (mem_filter.mp hn).2.symm
      have hl : (dy n:ℝ)*s.H j ≤ s.scale n := by
        rw [h]
        exact_mod_cast Nat.mul_le_mul_right _ (s.width_lower n)
      have hpos : (0:ℝ) < dy n := by exact_mod_cast dy_pos n
      apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16)
        (show 0 < (dy n:ℝ) * s.H j by positivity) hl)
      exact le_of_eq (by field_simp)
    _ = 16/(s.H j:ℝ) * ∑ n ∈ P, 1/(dy n:ℝ) := (mul_sum _ _ _).symm
    _ ≤ 16/(s.H j:ℝ) * ((s.y j:ℝ)+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (dy_sum _)

def Paid : Prop := ∀ P : Finset ℕ, ∑ j ∈ P, 16/(s.H j:ℝ) * ((s.y j:ℝ)+1) ≤ 1/2

lemma base_cost (hp : s.Paid) (v : Finset ℕ) : ∑ n ∈ v, 16/(s.scale n:ℝ) ≤ 1/2 := by
  have hm : (↑v : Set ℕ).MapsTo s.level (v.image s.level) :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  exact (sum_le_sum (fun j _ => s.level_cost v j)).trans (hp _)

lemma paid_fixed (hh : s.z = h) : s.Paid := by
  intro v
  have ht (j : ℕ) : 16/(s.H j:ℝ) * ((s.y j:ℝ)+1) ≤ (1/4:ℝ)*(1/2)^j := by
    have hz : s.H j = height j := by rw [H,hh]; rfl
    rw [hz]
    calc
      _ ≤ 16/(height j:ℝ) * (16*4^j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (show s.y j + 1 ≤ 16*4^j by have := s.ym hh j; omega)
      _ = _ := by
        rw [height_id]
        push_cast
        rw [show (8:ℝ)^j = 2^j*4^j by rw [← mul_pow]; norm_num, div_pow]
        field_simp
        ring

  have hs : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply le_trans (sum_le_sum (fun j _ => ht j))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

lemma total_cost (hp : s.Paid) (v : Finset ℕ) : ∑ n ∈ v, 16/(s.scale n:ℝ) < 1 :=
  (s.base_cost hp v).trans_lt (by norm_num)

end Schedule
end AGrowth
end
end

section
open Filter
noncomputable section
namespace AGrowth.Schedule

variable (s : Schedule) {a : ℕ → ℕ}

theorem realize (hd : s.Paid) : ∃ a, ASeq a ∧ s.Placed a := by
  obtain ⟨θ,a,hp,ha,hb⟩ := s.place
  have hn (i : ℕ) : 0 < a i := (s.apos _).trans_le (s.boundaries hp i).1
  exact ⟨a,band_free ha hn s.scale_mono s.scale_min hb (s.total_cost hd),hp⟩

lemma level_end (j : ℕ) : s.level (s.N j - 1) = j := by
  have h := s.npos j
  apply s.index_eq (by omega)
  intro i hi
  have := s.nstrict hi
  omega

lemma end_bound (ha : s.Placed a) (j : ℕ) :
    a (s.N j - 1) < 14*s.A j*s.N j := by
  have ht := dy_gt (s.N j - 1)
  have hun : s.N j ≤ 2*dy (s.N j - 1) := by omega
  have hl : s.A j ≤ dy (s.N j - 1) * s.H j := by
    rw [mul_comm]
    exact (s.an j).trans (hun.trans (Nat.mul_le_mul_right _ (by have := s.H_min j; omega)))
  have he := ha (s.N j-1)
  rw [s.level_end,Slot,if_neg hl.not_gt] at he
  exact he.2

lemma classical_bound (ha : s.Placed a) (n : ℕ) :
    a n ≤ 3 * (n+1)^2 * s.H (s.level n) ∨
    (a n ≤ 14 * s.A (s.level n) * s.N (s.level n) ∧
       s.A (s.level n) ≤ (n+1)*s.H (s.level n)) := by
  have hd : dy n ≤ n+1 := by
    rcases Nat.eq_zero_or_pos n with ht|ht
    · simp [ht,dy]
    exact (dy_le ht).trans (Nat.le_succ n)
  have hx := ha n
  unfold Slot at hx
  split_ifs at hx with hh
  · left
    apply hx.2.le.trans
    rw [← mul_assoc (dy n),← sq,mul_assoc 3]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _))
  exact Or.inr ⟨hx.2.le,(le_of_not_gt hh).trans (Nat.mul_le_mul_right _ hd)⟩

lemma levels_tend : Tendsto s.level atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (s.N j)] with n hn
  exact (s.nstrict.lt_iff_lt.mp (hn.trans_lt (s.at_level n))).le

lemma end_tends : Tendsto (fun j => s.N j - 1) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [s.nstrict.tendsto_atTop.eventually (eventually_gt_atTop i)] with j hj
  omega

lemma height_bits (n : ℕ) :
    height (s.level n) ≤ 1024 * (Nat.log 2 (n+1) + 1)^3 := by
  rw [height_id,show (8:ℕ) = 2^3 by decide,← pow_mul,mul_comm 3 (s.level n),pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  generalize he : s.level n = j
  cases j with
  | zero => simp
  | succ j =>
    have h1 := s.before (n := n) (j := j) (by omega)
    have h2 : s.y j ≤ Nat.log 2 (n+1) := by
      apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n+1 ≠ 0)).mpr
      exact h1.trans (Nat.le_succ n)
    rw [pow_succ]
    have := s.x_exp j
    have := s.low j
    omega

end AGrowth.Schedule
end
end

section
open Finset Filter
noncomputable section
namespace AGrowth

def Budget (B : ℕ → ℕ) : Prop :=
  (∀ j, 0 < B j) ∧ ∀ v : Finset ℕ, ∑ j ∈ v, 16/(B j:ℝ) ≤ 1/4

lemma dy_next (n : ℕ) : dy n ≤ n+1 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [dy]
  exact (dy_le hn).trans (Nat.le_succ n)

lemma GoodScale.filler {θ : ℝ} {A N H : ℕ} (g : GoodScale θ A N H) (ha : 0 < A)
    (n : ℕ) : ∃ x : ℕ, 4*(n+1)*A ≤ x ∧ x < (4*(n+1)+2)*A ∧ Band θ x A := by
  obtain ⟨S,hS,h⟩ := lattice_row g.cop g.qpos g.positive g.tiny (4*(n+1)*A) (D := 1)
    (by decide) ha (by simpa using g.low) (by simpa using g.high)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨hl,hu,hb⟩ := h _ hx
  refine ⟨x,hl,hu.trans_le ?_,hb⟩
  rw [add_mul]
  have := g.high
  omega

namespace Schedule
variable (s : Schedule) {a B : ℕ → ℕ}

def Pad (B : ℕ → ℕ) (n : ℕ) : Prop :=
  s.A (s.level n) ≤ dy n*s.H (s.level n) ∧ (n+1)*B (s.level n) < s.A (s.level n)

instance (B : ℕ → ℕ) (n : ℕ) : Decidable (s.Pad B n) := by unfold Pad; infer_instance

def paddedScale (B : ℕ → ℕ) (n : ℕ) :=
  if s.Pad B n then s.A (s.level n) else s.scale n

lemma A_large (j : ℕ) : s.H j ≤ s.A j := pow_mono (s.min_x j)

lemma padded_min (B : ℕ → ℕ) (n : ℕ) : 8 ≤ s.paddedScale B n := by
  unfold paddedScale
  split_ifs
  · exact le_trans (by have := s.H_min (s.level n); omega) (s.A_large _)
  exact s.scale_min n

lemma padded_le (B : ℕ → ℕ) (n : ℕ) : s.paddedScale B n ≤ s.scale n := by
  unfold paddedScale
  split_ifs with h
  · exact h.1.trans (Nat.mul_le_mul_right _ (s.width_lower n))
  exact le_rfl

lemma padded_mono (B : ℕ → ℕ) : Monotone (s.paddedScale B) := by
  intro m n h
  by_cases hn : s.Pad B n
  swap
  · rw [paddedScale, paddedScale,if_neg hn]
    exact (s.padded_le B m).trans (s.scale_mono h)
  conv_rhs => rw [paddedScale,if_pos hn]
  rcases lt_or_eq_of_le (s.level_mono h) with ht|ht
  · apply (s.padded_le B m).trans
    apply (Nat.mul_le_mul_right _ (s.width_upper m)).trans
    apply le_trans _ (s.a_strict.monotone (Nat.succ_le_of_lt ht))
    rw [s.grow]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (s.npos _) (show 1 ≤ 2 by decide))
  unfold paddedScale
  split_ifs with hm
  · rw [ht]
  have hl : dy m * s.H (s.level m) < s.A (s.level m) := by
    by_contra! hle
    apply hm
    refine ⟨hle,?_⟩
    rw [ht]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)).trans_lt hn.2
  rw [scale,width,if_pos hl]
  exact hl.le.trans (le_of_eq (congrArg s.A ht))

lemma pad_cost (hB : Budget B) (v : Finset ℕ) (j : ℕ) :
    ∑ n ∈ v.filter (fun n => s.level n = j), (if s.Pad B n then 16/(s.A j:ℝ) else 0)
        ≤ 16/(B j:ℝ) := by
  let P := (v.filter (fun n => s.level n = j)).filter (s.Pad B)
  have ht : P ⊆ range (s.A j / B j) := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    have h := hp.2
    rw [(mem_filter.mp hn).2] at h
    exact mem_range.mpr ((Nat.le_div_iff_mul_le (hB.1 j)).mpr h.le)
  have hcard : P.card * B j ≤ s.A j := by
    have h := card_le_card ht
    rw [card_range] at h
    exact (Nat.le_div_iff_mul_le (hB.1 j)).mp h
  have hp : (0:ℝ) < s.A j := by exact_mod_cast s.apos j
  have hb : (0:ℝ) < B j := by exact_mod_cast hB.1 j
  rw [← sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_div_iff₀ hp hb]
  have h' : (P.card:ℝ)*B j ≤ s.A j := by exact_mod_cast hcard
  change (P.card:ℝ)*16*B j ≤ 16*s.A j
  linarith

lemma padded_cost (hd : s.Paid) (hB : Budget B) (v : Finset ℕ) :
    ∑ n ∈ v, 16/(s.paddedScale B n:ℝ) < 1 := by
  let f := fun n => if s.Pad B n then 16/(s.A (s.level n):ℝ) else 0
  have hs : ∑ n ∈ v, f n ≤ 1/4 := by
    have hm : (↑v : Set ℕ).MapsTo s.level (v.image s.level) := fun _ h => mem_image_of_mem _ h
    rw [← sum_fiberwise_of_maps_to hm]
    apply le_trans _ (hB.2 (v.image s.level))
    apply sum_le_sum
    intro j _
    apply le_trans _ (s.pad_cost hB v j)
    apply sum_le_sum
    intro n hn
    unfold f
    rw [(mem_filter.mp hn).2]
  have hh := add_le_add (s.base_cost hd v) hs
  apply lt_of_le_of_lt _ (hh.trans_lt (by norm_num))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  dsimp only [f,paddedScale]
  split_ifs
  · exact le_add_of_nonneg_left (by positivity)
  exact le_add_of_nonneg_right le_rfl

end Schedule
end AGrowth
end
end

section
open Finset Filter
noncomputable section
namespace AGrowth.Schedule

variable (s : Schedule) {a b B : ℕ → ℕ}

def PadValues (B a b : ℕ → ℕ) : Prop :=
  ∀ n, if s.Pad B n then
    4*(n+1)*s.A (s.level n) ≤ b n ∧ b n < (4*(n+1)+2)*s.A (s.level n)
    else b n = a n

lemma filler_upper (hb : s.PadValues B a b) {n : ℕ} (h : s.Pad B n) :
    b n < 6*(n+1)*s.A (s.level n) := by
  have hn := hb n
  rw [if_pos h] at hn
  exact hn.2.trans_le (Nat.mul_le_mul_right _ (by omega))

lemma pad_below (ha : s.Placed a) (hb : s.PadValues B a b) (n : ℕ) : b n ≤ a n := by
  by_cases h : s.Pad B n
  · have ht := ha n
    rw [Slot,if_neg h.1.not_gt] at ht
    apply (s.filler_upper hb h).le.trans
    apply le_trans _ ht.1
    rw [mul_assoc 10,mul_comm (s.A _),← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (s.at_level n))
  have he := hb n
  rw [if_neg h] at he
  exact he.le

lemma pad_positive (ha : s.Placed a) (hb : s.PadValues B a b) (n : ℕ) : 0 < b n := by
  have hn := hb n
  split_ifs at hn
  · have := s.apos (s.level n)
    exact lt_of_lt_of_le (by positivity) hn.1
  rw [hn]
  exact (s.apos _).trans_le (s.boundaries ha n).1

lemma pad_order (ha : s.Placed a) (hma : StrictMono a)
    (hb : s.PadValues B a b) : StrictMono b := by
  intro m n h
  have hn := hb n
  split_ifs at hn with H
  swap
  · rw [hn]
    exact (s.pad_below ha hb m).trans_lt (hma h)
  apply lt_of_lt_of_le _ hn.1
  rcases lt_or_eq_of_le (s.level_mono h.le) with ht|ht
  · apply (s.pad_below ha hb m).trans_lt
    apply (s.boundaries ha m).2.trans_le
    exact (s.a_strict.monotone ht).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hm := hb m
  split_ifs at hm with hmp
  · apply hm.2.trans_le
    rw [ht]
    exact Nat.mul_le_mul_right _ (by omega)
  have hr : dy m*s.H (s.level m) < s.A (s.level m) := by
    by_contra! hle
    apply hmp
    refine ⟨hle,?_⟩
    rw [ht]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ h.le)).trans_lt H.2
  have hm' := ha m
  rw [Slot,if_pos hr] at hm'
  rw [hm]
  apply hm'.2.trans_le
  rw [ht] at hr ⊢
  rw [← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) ((dy_next m).trans (by omega))) hr.le

/-- The two bounds hold at each individual position, with a variable threshold. -/
def Bounds (B b : ℕ → ℕ) : Prop :=
  (∀ n, b n ≤ 6*(n+1)^2*s.H (s.level n) ∨
    (b n ≤ 14*s.A (s.level n)*s.N (s.level n) ∧ s.A (s.level n) ≤ (n+1)*B (s.level n))) ∧
  ∀ j, b (s.N j-1) < 14*s.A j*s.N j

lemma pad_bounds (ha : s.Placed a) (hb : s.PadValues B a b) : s.Bounds B b := by
  refine ⟨fun n => ?_,fun j => (s.pad_below ha hb _).trans_lt (s.end_bound ha j)⟩
  by_cases h : s.Pad B n
  · left
    apply (s.filler_upper hb h).le.trans
    rw [sq,←mul_assoc, mul_assoc _ _ (s.H _)]
    exact Nat.mul_le_mul_left _ (h.1.trans (Nat.mul_le_mul_right _ (dy_next n)))
  have hn := ha n
  have he := hb n
  rw [if_neg h] at he
  rw [he]
  unfold Slot at hn
  split_ifs at hn with hr
  · left
    apply hn.2.le.trans
    rw [← mul_assoc (dy n),← sq,mul_assoc 6]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dy_next n) _))
  right
  exact ⟨hn.2.le,le_of_not_gt (fun hlt => h ⟨le_of_not_gt hr,hlt⟩)⟩

theorem padded (hd : s.Paid) (hB : Budget B) : ∃ b, ASeq b ∧ s.Bounds B b := by
  obtain ⟨θ,⟨g⟩,a,ha,hm,h⟩ := s.place_grid
  choose f hf using fun n => (g (s.level n)).filler (s.apos _) n
  let b := fun n => if s.Pad B n then f n else a n
  have hb : s.PadValues B a b := by
    intro n
    unfold b
    split_ifs
    · exact ⟨(hf n).1,(hf n).2.1⟩
    rfl
  refine ⟨b,band_free (θ := θ) (s.pad_order ha hm hb) (s.pad_positive ha hb) (s.padded_mono B)
    (s.padded_min B) ?_ (s.padded_cost hd hB),s.pad_bounds ha hb⟩
  intro n
  unfold paddedScale b
  split_ifs
  · exact (hf n).2.2
  exact h n

end AGrowth.Schedule
end
end
end


/-! ## FlexAllowance -/

section
section
open Filter Finset
noncomputable section
namespace AGrowth

def seqX (r : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 10
  | j+1 => 2*(seqX r j+r j (seqX r j))+h j

def schedule (r : ℕ → ℕ → ℕ) (hr : ∀ j x, 3*r j x ≤ x) : Schedule where
  x := seqX r
  y := fun j => seqX r j + r j (seqX r j)
  z := h
  start := rfl
  initial := le_rfl
  up := h_mono
  step := fun j => by unfold h; omega
  low := fun j => Nat.le_add_right _ _
  high := fun j => by have := hr j (seqX r j); omega
  advance := fun _ => rfl

lemma h_eventually (s : Schedule) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, B*h j ≤ s.x j := by
  have hpow : ∀ j : ℕ, 4 ≤ j → j^2 ≤ 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2]
      nlinarith
  filter_upwards [eventually_ge_atTop 10,eventually_ge_atTop B] with j hj hb
  apply le_trans _ (s.x_exp j)
  have h1 : h j ≤ 4*j := by unfold h; omega
  nlinarith only [Nat.mul_le_mul hb h1, hpow j (by omega)]

lemma cutoff_bits (s : Schedule) (j : ℕ) :
    Nat.log 2 (s.N j - 1 + 1) + 1 = s.y j + 1 := by
  rw [Nat.sub_add_cancel (s.npos _),Schedule.N,Nat.log_pow (by decide : 1 < 2)]

end AGrowth
end
end

section
open Finset Filter
noncomputable section
namespace AGrowth

structure Allowance where
  e : ℕ → ℕ
  pos : ∀ j, 1 ≤ e j
  small : ∀ j, e j ≤ h j
  credit : Budget (fun j => 2 ^ e j)

namespace Allowance

def size (v : Allowance) (j : ℕ) := 2^v.e j

lemma size_pos (v : Allowance) (j : ℕ) : 0 < v.size j := v.credit.1 j

lemma size_le (v : Allowance) (j : ℕ) : v.size j ≤ height j := pow_mono (v.small _)

def locate (t : ℕ → ℕ) (j : ℕ) := Nat.find (show ∃ k : ℕ, k = j ∨ t k = j from ⟨j,Or.inl rfl⟩)

lemma locate_self (t : ℕ → ℕ) (j : ℕ) : locate t j ≤ j :=
  Nat.find_min' _ (Or.inl rfl)

lemma locate_image (t : ℕ → ℕ) (k : ℕ) : locate t (t k) ≤ k :=
  Nat.find_min' _ (Or.inr rfl)

lemma locate_bound (t : ℕ → ℕ) (P : Finset ℕ) (k : ℕ) :
    (P.filter (fun j => locate t j = k)).card ≤ 2 := by
  have hs : P.filter (fun j => locate t j = k) ⊆ {k,t k} := by
    intro j hj
    have ht : locate t j = j ∨ t (locate t j) = j := Nat.find_spec (show ∃ k : ℕ, k = j ∨ t k = j from ⟨j,Or.inl rfl⟩)
    rw [(mem_filter.mp hj).2] at ht
    simp only [mem_insert,mem_singleton]
    exact ht.imp Eq.symm Eq.symm
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

lemma halves (P : Finset ℕ) : ∑ k ∈ P, (1/2:ℝ)^(k/2) ≤ 4 := by
  let f := fun k : ℕ => k / 2
  have hm : (↑P : Set ℕ).MapsTo f (P.image f) := fun _ h => mem_image_of_mem _ h
  have hg : Summable (fun k : ℕ => (1/2:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht (l : ℕ) : ∑ k ∈ P.filter (fun k => f k = l), (1/2:ℝ)^(k/2) ≤ 2*(1/2:ℝ)^l := by
    let Q := P.filter (fun k => f k = l)
    have he : Q ⊆ {2*l,2*l+1} := by
      intro k hk
      have h1 : k / 2 = l := (mem_filter.mp hk).2
      simp only [mem_insert,mem_singleton]
      omega
    have hcard : Q.card ≤ 2 := (card_le_card he).trans ((card_insert_le _ _).trans (by simp))
    calc
      _ = ∑ _k ∈ Q, (1/2:ℝ)^l := by
        refine sum_congr rfl (fun k hk => ?_)
        rw [show k/2 = l from (mem_filter.mp hk).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (sum_le_sum (fun l _ => ht l))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (hg.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 2))
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

lemma fund (t : ℕ → ℕ) : Budget (fun j => 2 ^ (10 + locate t j/2)) := by
  refine ⟨fun _ => by positivity,fun P => ?_⟩
  have hf (k : ℕ) :
      ∑ j ∈ P.filter (fun j => locate t j = k), 16/((2^(10+locate t j/2):ℕ):ℝ)
        ≤ 1/32*(1/2:ℝ)^(k/2) := by
    let Q := P.filter (fun j => locate t j = k)
    calc
      _ = ∑ _j ∈ Q, 16/((2^(10+k/2):ℕ):ℝ) := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [(mem_filter.mp hj).2]
      _ ≤ (2:ℝ)*(16/((2^(10+k/2):ℕ):ℝ)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast locate_bound t P k) (by positivity)
      _ = _ := by push_cast; rw [pow_add,div_pow]; norm_num; ring
  have hm : (↑P : Set ℕ).MapsTo (locate t) (P.image (locate t)) :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans (sum_le_sum (fun k _ => hf k))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (halves _)
    (by norm_num : (0:ℝ) ≤ 1/32))
  norm_num

def sparse (t : ℕ → ℕ) : Allowance where
  e := fun j => 10 + locate t j/2
  pos := fun _ => by omega
  small := fun j => by have := locate_self t j; unfold h; omega
  credit := fund t

lemma sparse_le (t : ℕ → ℕ) (k : ℕ) : (sparse t).size (t k) ≤ 2^(10+k/2) :=
  pow_mono (Nat.add_le_add_left (Nat.div_le_div_right (locate_image t k)) _)

end Allowance
end AGrowth
end
end
end


/-! ## FlexFineSchedule -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {p : ℝ}

variable (v : Allowance)

def rstep (p : ℝ) (j x : ℕ) := ⌊(p-2)*(x:ℝ)⌋₊ - 3*v.e j

lemma rstep_le (hp : 2 < p) (hu : p ≤ 7/3) (j x : ℕ) : 3*rstep v p j x ≤ x := by
  apply (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
  have ht := Nat.floor_le (show 0 ≤ (p-2)*(x:ℝ) from
    mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have he : 3*(⌊(p-2)*(x:ℝ)⌋₊:ℝ) ≤ x := by
    nlinarith only [ht,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) x)]
  exact_mod_cast he

def realSchedule (hp : 2 < p) (hu : p ≤ 7/3) : Schedule :=
  schedule (rstep v p) (rstep_le v hp hu)

lemma real_y (hp : 2 < p) (hu : p ≤ 7/3) (j : ℕ) :
    (realSchedule v hp hu).y j =
      (realSchedule v hp hu).x j + rstep v p j ((realSchedule v hp hu).x j) := rfl

lemma box_error (s : Schedule) (hp : 2 < p) :
    ∀ᶠ j : ℕ in atTop, 3*(h j:ℝ) ≤ (p-2)*(s.x j:ℝ) := by
  have hh : 0 < p-2 := by linarith
  obtain ⟨C,hC⟩ := exists_nat_gt (3/(p-2))
  filter_upwards [h_eventually s C] with j hj
  have ht : (C:ℝ)*h j ≤ s.x j := by exact_mod_cast hj
  nlinarith only [mul_le_mul_of_nonneg_left ht hh.le,
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hh).mp hC) (show (0:ℝ) < h j by unfold h; positivity)]

lemma box_area (hp : 2 < p) (hu : p ≤ 7/3) (j : ℕ)
    (he : 3*(v.e j:ℝ) ≤ (p-2)*((realSchedule v hp hu).x j:ℝ)) :
    let s := realSchedule v hp hu
    (s.x j:ℝ)+s.y j + (v.e j:ℝ)*p ≤ (s.x j:ℝ)*p := by
  let s := realSchedule v hp hu
  have hn : 3*v.e j ≤ ⌊(p-2)*(s.x j:ℝ)⌋₊ := Nat.le_floor (by push_cast; exact he)
  have ht := Nat.floor_le (show 0 ≤ (p-2)*(s.x j:ℝ) by
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
  change (s.x j:ℝ) + s.y j + (v.e j:ℝ)*p ≤ (s.x j:ℝ)*p
  have hy : s.y j = s.x j + (⌊(p-2)*(s.x j:ℝ)⌋₊ - 3*v.e j) := rfl
  rw [hy,Nat.cast_add,Nat.cast_sub hn]
  push_cast
  nlinarith only [ht, mul_le_mul_of_nonneg_left (show p ≤ 3 by linarith)
    (Nat.cast_nonneg (α := ℝ) (v.e j))]

lemma box_width (hp : 2 < p) (hu : p ≤ 7/3) (j : ℕ) :
    let s := realSchedule v hp hu
    (s.x j:ℝ)+s.y j ≤ (s.y j:ℝ)*(p/(p-1)) + 4*v.e j := by
  let s := realSchedule v hp hu
  have h1 : 0 < p-1 := by linarith
  have hy : s.y j = s.x j + (⌊(p-2)*(s.x j:ℝ)⌋₊ - 3*v.e j) := rfl
  have ht : (s.x j:ℝ)+⌊(p-2)*(s.x j:ℝ)⌋₊ ≤ (s.y j:ℝ)+3*v.e j := by
    exact_mod_cast (show s.x j + ⌊(p-2)*(s.x j:ℝ)⌋₊ ≤ s.y j + 3*v.e j by omega)
  have he := Nat.lt_floor_add_one ((p-2)*(s.x j:ℝ))
  have hm : (1:ℝ) ≤ v.e j := by exact_mod_cast (show 1 ≤ v.e j from v.pos j)
  change (s.x j:ℝ)+s.y j ≤ (s.y j:ℝ)*(p/(p-1)) + 4*v.e j
  rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ h1]
  nlinarith only [ht,he,hm,mul_le_mul_of_nonneg_right hp.le (hm.trans' (by norm_num))]

lemma binary_eq (m : ℕ) : ((2^m:ℕ):ℝ) = (2:ℝ)^(m:ℝ) := by
  rw [Real.rpow_natCast]
  norm_cast

lemma binary_mul (m : ℕ) (x : ℝ) : ((2^m:ℕ):ℝ)^x = (2:ℝ)^((m:ℝ)*x) := by
  rw [binary_eq,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]

lemma Schedule.block_width (s : Schedule) {i : ℕ} (hi : 0 < s.level i) :
    s.x (s.level i) ≤ 3 * Nat.log 2 (i+1) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have ht := s.before (j := j) (n := i) (by omega)
  have hl : s.y j ≤ Nat.log 2 (i+1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : i+1 ≠ 0)).mpr
      (ht.trans (Nat.le_succ i))
  rw [hj,s.advance]
  have := s.min_x j
  have := s.low j
  omega

end AGrowth
end
end


/-! ## FlexFineExample -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {p : ℝ}

lemma Schedule.small_height (s : Schedule) (hp : 2 < p) :
    ∀ᶠ n : ℕ in atTop, (height (s.level n):ℝ) ≤ ((n:ℝ)+1)^(p-2) := by
  filter_upwards [s.levels_tend.eventually (box_error s hp),
    s.levels_tend.eventually (eventually_gt_atTop 0)] with n hn hi
  let l := Nat.log 2 (n+1)
  have hl : (s.x (s.level n):ℝ) ≤ 3*(l:ℝ) := by exact_mod_cast s.block_width hi
  have hh : 0 ≤ p-2 := by linarith
  have ht : ((2^l:ℕ):ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  apply le_trans _ (Real.rpow_le_rpow (by positivity) ht hh)
  rw [height,binary_eq,binary_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [hn,mul_le_mul_of_nonneg_left hl hh]

variable (v : Allowance)

lemma real_large (hp : 2 < p) (hu : p ≤ 7/3) :
    let s := realSchedule v hp hu
    ∀ᶠ j : ℕ in atTop,
      (s.A j:ℝ)*s.N j*(v.size j:ℝ)^p ≤ (s.A j:ℝ)^p := by
  let s := realSchedule v hp hu
  filter_upwards [box_error s hp] with j hj
  unfold Schedule.A Schedule.N Allowance.size
  rw [binary_mul,binary_mul,binary_eq,binary_eq,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have hl : (v.e j:ℝ) ≤ h j := by exact_mod_cast v.small j
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (box_area v hp hu j
    ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3)).trans hj))

lemma real_high (hp : 2 < p) (hu : p ≤ 7/3) (ha : (realSchedule v hp hu).Bounds v.size a) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ 14*((n:ℝ)+1)^p := by
  let s := realSchedule v hp hu
  filter_upwards [s.small_height hp,s.levels_tend.eventually (real_large v hp hu)] with n hn he
  let j := s.level n
  have hp0 : 0 < p := by linarith
  have hpos : 0 < (v.size j:ℝ) := by exact_mod_cast v.size_pos j
  rcases ha.1 n with hh|⟨hh,hl⟩
  · have ht : (a n:ℝ) ≤ 14*((n:ℝ)+1)^2*height j := by
      exact_mod_cast hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 6 ≤ 14)))
    apply ht.trans
    apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
    rw [mul_assoc,← Real.rpow_two,← Real.rpow_add (by positivity),add_sub_cancel]
  have hl' : (s.A j:ℝ) ≤ ((n:ℝ)+1)*v.size j := by exact_mod_cast hl
  have ht := Real.rpow_le_rpow (Nat.cast_nonneg _) hl' hp0.le
  rw [Real.mul_rpow (by positivity) hpos.le] at ht
  have hv := le_of_mul_le_mul_right (he.trans ht) (Real.rpow_pos_of_pos hpos p)
  have hx : (a n:ℝ) ≤ 14*(s.A j:ℝ)*s.N j := by exact_mod_cast hh
  rw [mul_assoc] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left hv (by norm_num))

lemma ceiling_of_large (hp : 2 < p)
    (h : ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ 14*((n:ℝ)+1)^p) : PowerCeiling a p := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let K := (range M).sup a
  refine ⟨(K:ℝ)+14,by positivity,fun n => ?_⟩
  rcases lt_or_ge n M with hh|hh
  · have h1 : (a n:ℝ) ≤ K := by exact_mod_cast (show a n ≤ K from le_sup (f:=a) (mem_range.mpr hh))
    exact (h1.trans (le_add_of_nonneg_right (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) (by linarith)))
  exact (hM n hh).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
    (by positivity))

lemma real_low (hp : 2 < p) (hu : p ≤ 7/3) (ha : (realSchedule v hp hu).Bounds v.size a) (j : ℕ) :
    let s := realSchedule v hp hu
    (a (s.N j-1):ℝ) ≤ 14*(s.N j:ℝ)^dual p*(v.size j:ℝ)^4 := by
  let s := realSchedule v hp hu
  have h1 : (s.A j:ℝ)*s.N j ≤ (s.N j:ℝ)^dual p * (v.size j:ℝ)^4 := by
    unfold Schedule.A Schedule.N Allowance.size
    rw [binary_mul,binary_eq,binary_eq,binary_eq,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [mul_comm (v.e j:ℝ)]
    exact box_width v hp hu j
  have ht : (a (s.N j-1):ℝ) ≤ 14*(s.A j:ℝ)*s.N j := by exact_mod_cast (ha.2 j).le
  apply ht.trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

end AGrowth
end
end


/-! ## FlexFineFinish -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {p : ℝ}

lemma Schedule.subpower (s : Schedule) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∀ᶠ j : ℕ in atTop, B*(height j:ℝ)^4 < (s.N j:ℝ)^ε := by
  obtain ⟨D,hD⟩ := exists_nat_gt B
  have hBD : B < (2:ℝ)^(D:ℝ) := by
    rw [Real.rpow_natCast]
    exact hD.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := D)))
  obtain ⟨C,hC⟩ := exists_nat_gt (((D:ℝ)+4)/ε)
  filter_upwards [h_eventually s C] with j hj
  have h1 : (1:ℝ) ≤ h j := by exact_mod_cast (show 1 ≤ h j by unfold h; omega)
  have h2 : (C:ℝ)*h j ≤ s.y j := by exact_mod_cast hj.trans (s.low j)
  have h3 : 0 < (height j:ℝ) := by exact_mod_cast height_pos j
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hBD (pow_pos h3 4))
  rw [height,Schedule.N,binary_mul,binary_eq,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hC)
      (show (0:ℝ) < h j by linarith),mul_le_mul_of_nonneg_right h2 hε.le,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D)]

theorem exponent_example (hp : 2 < p) (hu : p ≤ 7/3) :
    ∃ a, Standard a ∧ PowerCeiling a p ∧
      (∀ M : ℕ, ∃ n ≥ M, (a n:ℝ) ≤ 14 * ((n:ℝ)+1)^dual p *
        (1024*((Nat.log 2 (n+1):ℝ)+1)^3)^4) ∧
      (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B → ∀ M : ℕ, ∃ n ≥ M,
        B*(a n:ℝ) < ((n:ℝ)+1)^(dual p+ε)) := by
  let v := Allowance.sparse id
  let s := realSchedule v hp hu
  obtain ⟨a,ha,ht⟩ := s.padded (s.paid_fixed rfl) v.credit
  have hN (j : ℕ) : (↑(s.N j-1:ℕ):ℝ)+1 = s.N j := by
    exact_mod_cast Nat.sub_add_cancel (s.npos j)
  refine ⟨a,standard_iff.mpr ha,ceiling_of_large hp (real_high v hp hu ht),?_,?_⟩
  · intro M
    obtain ⟨j,hj⟩ := (s.end_tends.eventually (eventually_ge_atTop M)).exists
    refine ⟨s.N j-1,hj,?_⟩
    rw [hN j]
    apply (real_low v hp hu ht j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have h := s.height_bits (s.N j-1)
    rw [s.level_end] at h
    exact_mod_cast (v.size_le j).trans h
  intro ε hε B hB M
  obtain ⟨j,hj,h⟩ := ((s.end_tends.eventually (eventually_ge_atTop M)).and
    (s.subpower hε (B*14))).exists
  refine ⟨s.N j-1,hj,?_⟩
  have hp' : 0 < (s.N j:ℝ) := by exact_mod_cast s.npos j
  rw [hN j,Real.rpow_add hp']
  apply (mul_le_mul_of_nonneg_left (real_low v hp hu ht j) hB.le).trans_lt
  have hh := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ v.size j)
      (by exact_mod_cast v.size_le j : (v.size j:ℝ) ≤ height j) 4)
    (by positivity : 0 ≤ B*14)).trans_lt h
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos hp' (dual p)))
  ring

/-- A sequence with the ceiling n^p has an optimal universal lower power. -/
theorem optimal_exponent (hp : 2 < p) (hu : p ≤ 7/3) (r : ℝ) :
    (∀ a, Standard a → PowerCeiling a p → ∀ B : ℝ, 0 < B →
      ∀ᶠ n : ℕ in atTop, B*((n:ℝ)+1)^r < (a n:ℝ)) ↔ r ≤ dual p := by
  constructor
  · intro h
    by_contra! hr
    obtain ⟨a,ha,hc,_,hl⟩ := exponent_example hp hu
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h a ha hc 1 one_pos)
    obtain ⟨n,hn,hlt⟩ := hl (r-dual p) (by linarith) 1 one_pos M
    rw [one_mul,add_sub_cancel] at hlt
    have ht := hM n hn
    rw [one_mul] at ht
    exact ht.not_ge hlt.le
  intro hr a ha hc B hB
  filter_upwards [conjugate_law (standard_iff.mp ha) hp hu hc B hB] with n hn
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ n+1) hr) hB.le).trans_lt hn

end AGrowth
end
end


/-! ## FlexArbitrary -/

section
open Filter
noncomputable section
namespace AGrowth

variable {p : ℝ}

/-- No function tending to infinity, however slowly, gives a uniform improvement.
Even the liminf after this extra division can be zero for one witness. -/
theorem arbitrary_factor (hp : 2 < p) (hu : p ≤ 7/3)
    {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∃ a, Standard a ∧ PowerCeiling a p ∧
      ∀ C : ℝ, 0 < C → ∀ M : ℕ, ∃ n ≥ M,
        C*(a n:ℝ) < ((n:ℝ)+1)^dual p * g n := by
  choose t ht using fun k : ℕ => eventually_atTop.mp
    ((eventually_gt_atTop k).and (hg.eventually
      (eventually_gt_atTop ((k:ℝ)*14*((2:ℝ)^(10+k/2))^4))))
  let v := Allowance.sparse t
  let s := realSchedule v hp hu
  obtain ⟨a,ha,ht'⟩ := s.padded (s.paid_fixed rfl) v.credit
  refine ⟨a,standard_iff.mpr ha,ceiling_of_large hp (real_high v hp hu ht'),?_⟩
  intro C hC M
  obtain ⟨l,hl⟩ := exists_nat_gt C
  let k := max M l
  let j := t k
  let n := s.N j-1
  have hk : k < j := (ht k _ le_rfl).1
  have hj : j ≤ n := by
    have h1 := s.x_exp j
    have h2 := s.low j
    have h3 : j < 2^j := Nat.lt_two_pow_self
    have h4 : s.y j < s.N j := Nat.lt_two_pow_self
    unfold n
    omega
  have hl' : C ≤ k := hl.le.trans (by exact_mod_cast (le_max_right M l))
  have he : (v.size j:ℝ) ≤ (2:ℝ)^(10+k/2) := by exact_mod_cast Allowance.sparse_le t k
  have ht0 : (n:ℝ)+1 = s.N j := by exact_mod_cast Nat.sub_add_cancel (s.npos j)
  have hh : C*14*(v.size j:ℝ)^4 < g n := by
    apply lt_of_le_of_lt _ (ht k n hj).2
    exact mul_le_mul (mul_le_mul_of_nonneg_right hl' (by norm_num))
      (pow_le_pow_left₀ (by positivity) he 4) (by positivity) (by positivity)
  refine ⟨n,(le_max_left _ l).trans (hk.le.trans hj),?_⟩
  rw [ht0]
  have hp' : 0 < (s.N j:ℝ) := by exact_mod_cast s.npos j
  apply (mul_le_mul_of_nonneg_left (real_low v hp hu ht' j) hC.le).trans_lt
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos hp' (dual p)))
  ring

/-- Exact characterization for every nondecreasing comparison function. -/
theorem sharp_factor (hp : 2 < p) (hu : p ≤ 7/3)
    {g : ℕ → ℝ} (hm : Monotone g) :
    (∀ a, Standard a → PowerCeiling a p →
      ∀ᶠ i : ℕ in atTop, ((i:ℝ)+1)^dual p * g i < (a i:ℝ)) ↔
      BddAbove (Set.range g) := by
  constructor
  · intro h
    by_contra hn
    have ht : Tendsto g atTop atTop := tendsto_atTop.2 (fun R => by
        have ht : ∃ n, R < g n := by
          by_contra! hh
          exact hn ⟨R,by rintro _ ⟨n,rfl⟩; exact hh n⟩
        obtain ⟨n,hr⟩ := ht
        filter_upwards [eventually_ge_atTop n] with m hm'
        exact hr.le.trans (hm hm'))
    obtain ⟨a,ha,hc,hl⟩ := arbitrary_factor hp hu ht
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h a ha hc)
    obtain ⟨n,hn,hlt⟩ := hl 1 one_pos M
    rw [one_mul] at hlt
    exact (hM n hn).not_ge hlt.le
  rintro ⟨B,hB⟩ a ha hc
  filter_upwards [conjugate_law (standard_iff.mp ha) hp hu hc (|B|+1) (by positivity)]
    with n hn
  rw [mul_comm]
  have hle : g n ≤ |B|+1 :=
    (hB ⟨n,rfl⟩).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_lt hn

end AGrowth
end
end


/-! ## Slow -/

section
open Filter Finset
noncomputable section
namespace AGrowth

def tower (j : ℕ) : ℕ := 2^(2^j)

def Slow (F : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < F n) ∧ Monotone F ∧
  ∃ D : ℕ, 0 < D ∧ ∀ j, F (tower (j+1)) ≤ D*F (tower j)

lemma tower_pos (j : ℕ) : 0 < tower j := by unfold tower; positivity
lemma tower_mono : Monotone tower := fun _ _ h => pow_mono (pow_mono h)
lemma tower_sq (j : ℕ) : tower (j+1) = tower j ^ 2 := by
  unfold tower
  rw [pow_succ,pow_mul]

def fee (F : ℕ → ℕ) (j : ℕ) : ℝ := (2:ℝ)^j/F (tower j)

variable {F : ℕ → ℕ}

lemma cost_tower (hf : Slow F) : Cost F ↔ Summable (fee F) := by
  let f := fun j : ℕ => 1/(F (2^j):ℝ)
  have hn : ∀ j, 0 ≤ f j := fun _ => by unfold f; positivity
  have hm : ∀ ⦃i j⦄, 0 < i → i ≤ j → f j ≤ f i := by
    intro i j _ hij
    exact one_div_le_one_div_of_le
      (by exact_mod_cast hf.1 (2^i) (by positivity))
      (by exact_mod_cast hf.2.1 (pow_mono hij))
  have hh : (fun j : ℕ => (2:ℝ)^j*f (2^j)) = fee F := by
    funext j
    simp [fee,tower,f,div_eq_mul_inv]
  rw [←hh, summable_condensed_iff_of_nonneg hn hm]
  exact Iff.rfl

lemma square_dominated (j : ℕ) (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    nlinarith

lemma bits_bound (n : ℕ) : n < 2^bits n := Nat.lt_pow_succ_log_self (by decide) _
lemma from_bits {m n : ℕ} (hn : 0 < n) (he : n < 2^m) : bits n ≤ m := by
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).lt_iff_lt.mp
    ((Nat.pow_log_le_self 2 hn.ne').trans_lt he)
lemma bits_pow (n : ℕ) (hn : 0 < n) : 2^bits n ≤ 2*n := by
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')

/-- Parameters chosen before the subsequence of exceptional stages. -/
structure Parameters (F : ℕ → ℕ) where
  slow : Slow F
  summable : Summable (fee F)
  M : ℕ
  large : 2^20 ≤ M
  initial : bits (F (tower 0)) ≤ M
  rise : ∀ j, F (tower (j+1)) ≤ 2^M * F (tower j)
  budget : 384 * (∑' j, fee F j) ≤ M

theorem parameters (hf : Slow F) (hc : Cost F) : Nonempty (Parameters F) := by
  obtain ⟨D,hD,h⟩ := hf.2.2
  obtain ⟨C,hc'⟩ := exists_nat_gt (384 * (∑' j, fee F j))
  let M := C+D+bits (F (tower 0))+2^20
  refine ⟨⟨hf,(cost_tower hf).mp hc,M, by unfold M; omega, by unfold M; omega,?_,?_⟩⟩
  · intro j
    exact (h j).trans (Nat.mul_le_mul_right _
      ((show D ≤ M by unfold M; omega).trans Nat.lt_two_pow_self.le))
  exact hc'.le.trans (by exact_mod_cast (show C ≤ M by unfold M; omega))

namespace Parameters
variable (P : Parameters F)

def z (j : ℕ) := P.M + bits (F (tower j))

include P in
lemma pos (j : ℕ) : 0 < F (tower j) := P.slow.1 _ (tower_pos j)
lemma nonneg (j : ℕ) : 0 ≤ fee F j := by unfold fee; positivity
lemma Mpos : 0 < P.M := lt_of_lt_of_le (by decide) P.large
lemma Mdom : P.M^2 ≤ 2^P.M := square_dominated _ (le_trans (by decide) P.large)
lemma zm : Monotone P.z := fun _ _ h =>
  Nat.add_le_add_left (bits_mono (P.slow.2.1 (tower_mono h))) _
lemma start : P.z 0 ≤ 2*P.M := by unfold z; have := P.initial; omega
lemma min (j : ℕ) : P.M ≤ P.z j := Nat.le_add_right _ _
lemma step (j : ℕ) : P.z (j+1) ≤ P.z j + P.M := by
  have ht : F (tower (j+1)) < 2^(P.M + bits (F (tower j))) := by
    rw [pow_add]
    exact (P.rise j).trans_lt (Nat.mul_lt_mul_of_pos_left (bits_bound _) (by positivity))
  have hh := from_bits (P.pos (j+1)) ht
  unfold z
  omega

lemma upper (j : ℕ) : P.z j ≤ (j+2)*P.M := by
  induction j with
  | zero => exact P.start
  | succ j ih =>
    have := P.step j
    rw [show j+1+2 = j+2+1 by omega,Nat.succ_mul]
    omega

lemma lower (j : ℕ) : 2^P.M * F (tower j) ≤ 2^P.z j := by
  rw [z,pow_add]
  exact Nat.mul_le_mul_left _ (bits_bound _).le

lemma higher (j : ℕ) : 2^P.z j ≤ 2^(P.M+1) * F (tower j) := by
  rw [z,pow_add,pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ (bits_pow _ (P.pos _))

lemma reserve (j : ℕ) : 20+j ≤ P.z j := by
  have hp : (0:ℝ) < F (tower j) := by exact_mod_cast P.pos j
  have h0 : fee F j ≤ P.M := by
    have ht := P.summable.le_tsum j (fun i _ => nonneg i)
    have hh := P.budget
    linarith only [ht,hh,nonneg (F:=F) j]
  have h1 : 2^j ≤ P.M*F (tower j) := by exact_mod_cast (div_le_iff₀ hp).mp h0
  apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
  rw [pow_add]
  calc
    _ ≤ 2^20 * (P.M*F (tower j)) := Nat.mul_le_mul_left _ h1
    _ = (2^20*P.M)*F (tower j) := by ring
    _ ≤ 2^P.M * F (tower j) := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ P.large).trans (by rw [←sq]; exact P.Mdom))
    _ ≤ _ := P.lower _

end Parameters
end AGrowth
end
end


/-! ## Adaptive -/

section
open Filter Finset
noncomputable section
namespace AGrowth.Parameters

variable {F : ℕ → ℕ} (P : Parameters F) (t : ℕ → ℕ)

def jump (j x : ℕ) := Min.min (x/3) (P.z j-2*(Allowance.sparse t).e j)

def position : ℕ → ℕ
  | 0 => P.z 0
  | j+1 => 2*(position j + P.jump t j (position j)) + P.z j

def grid : Schedule where
  x := P.position t
  y := fun j => P.position t j + P.jump t j (P.position t j)
  z := P.z
  start := rfl
  initial := by have := P.reserve 0; omega
  up := P.zm
  step := fun j => by have := P.step j; have := P.min j; omega
  low := fun _ => Nat.le_add_right _ _
  high := fun j => by unfold jump; omega
  advance := fun _ => rfl

lemma grid_y (j : ℕ) : (P.grid t).y j = (P.grid t).x j +
    Min.min ((P.grid t).x j/3) (P.z j-2*(Allowance.sparse t).e j) := rfl

lemma grid_step (j : ℕ) :
    (P.grid t).x (j+1) = 2*(P.grid t).y j + P.z j := rfl

lemma span (j : ℕ) : (P.grid t).y j + 1 ≤ 12*P.M*2^j := by
  let s := P.grid t
  have ht : s.x j + 3*P.z j + 3*P.M ≤ 12*P.M*2^j := by
    induction j with
    | zero =>
      rw [show s.x 0 = P.z 0 from rfl,pow_zero,mul_one]
      have := P.start
      omega
    | succ j ih =>
      have hz := P.step j
      have hu : s.y j ≤ s.x j + P.z j := by
        exact (P.grid_y t j).trans_le (Nat.add_le_add_left ((min_le_right _ _).trans (Nat.sub_le _ _)) _)
      rw [pow_succ,←mul_assoc,show s.x (j+1) = 2*s.y j+P.z j from rfl]
      omega
  have hu : s.y j ≤ s.x j + P.z j :=
    (P.grid_y t j).trans_le (Nat.add_le_add_left ((min_le_right _ _).trans (Nat.sub_le _ _)) _)
  have := P.Mpos
  change s.y j+1 ≤ _
  omega

lemma level_fee (j : ℕ) :
    let s := P.grid t
    16/(s.H j:ℝ) * ((s.y j:ℝ)+1) ≤ (192/(P.M:ℝ))*fee F j := by
  let s := P.grid t
  have hm : (0:ℝ) < P.M := by exact_mod_cast P.Mpos
  have hp : (0:ℝ) < F (tower j) := by exact_mod_cast P.pos j
  have hh : (0:ℝ) < s.H j := by exact_mod_cast s.H_pos j
  have h1 : (P.M:ℝ)^2 * F (tower j) ≤ s.H j := by
    exact_mod_cast ((Nat.mul_le_mul_right _ P.Mdom).trans (P.lower j))
  have h2 : (s.y j:ℝ)+1 ≤ 12*P.M*(2:ℝ)^j := by exact_mod_cast P.span t j
  calc
    _ ≤ 16/((P.M:ℝ)^2*F (tower j)) * (12*P.M*(2:ℝ)^j) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) h1) h2
        (by positivity) (by positivity)
    _ = _ := by unfold fee; field_simp; ring

lemma affordable : (P.grid t).Paid := by
  intro v
  have hm : (0:ℝ) < P.M := by exact_mod_cast P.Mpos
  apply le_trans (sum_le_sum (fun j _ => P.level_fee t j))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (P.summable.sum_le_tsum _ (fun _ _ => nonneg _)) (by positivity : (0:ℝ) ≤ 192/P.M))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hm (by norm_num)]
  linarith only [P.budget]

lemma spacing (j : ℕ) : 2*(Allowance.sparse t).e j ≤ P.z j := by
  have hh := Allowance.locate_self t j
  have hl := P.reserve j
  unfold Allowance.sparse
  dsimp only
  omega

lemma size_upper (j : ℕ) :
    let s := P.grid t
    let v := Allowance.sparse t
    s.N j*v.size j^2 ≤ s.A j*s.H j := by
  dsimp only [Schedule.A,Schedule.N,Schedule.H,Allowance.size]
  rw [← pow_mul,←pow_add,←pow_add]
  apply pow_mono
  rw [P.grid_y]
  change _ ≤ (P.grid t).x j + P.z j
  have := P.spacing t j
  omega

lemma size_lower :
    let s := P.grid t
    let v := Allowance.sparse t
    ∀ᶠ j : ℕ in atTop, s.A j*s.H j ≤ s.N j*v.size j^2 := by
  let s := P.grid t
  filter_upwards [h_eventually s P.M] with j hj
  have hx : 3*P.z j ≤ s.x j := by
    apply le_trans _ hj
    unfold h
    nlinarith only [P.upper j, Nat.zero_le P.M]
  dsimp only [Schedule.A,Schedule.N,Schedule.H,Allowance.size]
  rw [← pow_mul,←pow_add,←pow_add]
  apply pow_mono
  rw [P.grid_y]
  change s.x j + P.z j ≤ (s.x j + Min.min (s.x j / 3)
    (P.z j - 2*(Allowance.sparse t).e j)) + (Allowance.sparse t).e j*2
  omega

end AGrowth.Parameters
end
end


/-! ## SlowRate -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {F : ℕ → ℕ}

lemma Slow.rate (hf : Slow F) : Rate F := by
  obtain ⟨D,hD,hd⟩ := hf.2.2
  let B := D+F (tower 0)
  have hp : 0 < B := by unfold B; omega
  have hb (i : ℕ) : F (tower i) ≤ 2^((i+1)*B) := by
    induction i with
    | zero =>
      rw [zero_add,one_mul]
      exact (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le
    | succ i hi =>
      rw [Nat.succ_mul,add_comm ((i+1)*B),pow_add]
      exact (hd i).trans (Nat.mul_le_mul ((show D ≤ B by unfold B; omega).trans
        Nat.lt_two_pow_self.le) hi)
  let J := 9*B+4
  have ht (j : ℕ) (hj : J ≤ j) : F (tower (j+1))^3 ≤ tower j := by
    apply (Nat.pow_le_pow_left (hb _) _).trans
    rw [←pow_mul]
    apply pow_mono
    apply le_trans _ (square_dominated j (by unfold J at hj; omega))
    unfold J at hj
    nlinarith
  refine ⟨hf.1,F (tower J)^3,pow_pos (hf.1 _ (tower_pos J)) 3,fun n hn => ?_⟩
  by_cases he : n ≤ tower J
  · exact (Nat.pow_le_pow_left (hf.2.1 he) _).trans (Nat.le_mul_of_pos_right _ hn)
  have hex : ∃ j, n ≤ tower j := by
    exact ⟨n,Nat.lt_two_pow_self.le.trans (pow_mono Nat.lt_two_pow_self.le)⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro heq
    have h := Nat.find_spec hex
    rw [heq] at h
    exact he (h.trans (tower_mono (Nat.zero_le _))))
  have hnj := Nat.find_spec hex
  rw [hj] at hnj
  have hjn : tower j ≤ n := (lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))).le
  have hjJ : J ≤ j := by
    by_contra! hlt
    exact he (hnj.trans (tower_mono hlt))
  exact (Nat.pow_le_pow_left (hf.2.1 hnj) _).trans ((ht j hjJ).trans
    (hjn.trans (Nat.le_mul_of_pos_left _ (pow_pos (hf.1 _ (tower_pos J)) _))))

theorem slow_law {a : ℕ → ℕ} (hf : Slow F) (ha : Standard a) (hg : Grows a F) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, B*(n+1)^2 < a n * F (n+1) := by
  have hn : Within a a := ⟨1,by decide,fun i => by simp⟩
  exact lower_law (standard_iff.mp ha) (hn.mild ha.1 hg hf.rate hf.2.1) hf.1 hf.2.1 hg B

end AGrowth
end
end


/-! ## AdaptiveLaw -/

section
open Filter Finset
noncomputable section
namespace AGrowth

lemma Schedule.last_large (s : Schedule) (j : ℕ) : j ≤ s.N j-1 := by
  have h1 := s.x_exp j
  have h2 := s.low j
  have h3 : j < 2^j := Nat.lt_two_pow_self
  have h4 : s.y j < s.N j := Nat.lt_two_pow_self
  omega

namespace Parameters
variable {F a : ℕ → ℕ} (P : Parameters F) (t : ℕ → ℕ)

def constant (P : Parameters F) := 2^(P.M+1)*F (tower 0)

def other (P : Parameters F) := (2^P.M)^(12*P.M)

lemma close_at_start (n : ℕ) :
    let s := P.grid t
    s.H (s.level n) ≤ P.constant * F (n+1) := by
  let s := P.grid t
  have hu : F (tower (s.level n)) ≤ F (tower 0)*F (n+1) := by
    cases hj : s.level n with
    | zero => exact Nat.le_mul_of_pos_right _ (P.slow.1 _ (by omega))
    | succ j =>
      have hx := s.x_exp j
      have hy := s.low j
      have ht : tower (j+1) ≤ s.N j := by
        apply pow_mono
        rw [pow_succ]
        omega
      have hn : s.N j ≤ n := s.before (by omega)
      exact (P.slow.2.1 (ht.trans (hn.trans (Nat.le_succ n)))).trans
        (Nat.le_mul_of_pos_left _ (P.pos 0))
  exact (P.higher (s.level n)).trans
    ((Nat.mul_le_mul_left _ hu).trans (le_of_eq (mul_assoc _ _ _).symm))

lemma close_at_end (j : ℕ) : F ((P.grid t).N j) ≤ P.other * (P.grid t).H j := by
  let s := P.grid t
  have h1 (k : ℕ) : F (tower (j+k)) ≤ (2^P.M)^k*F (tower j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (P.rise (j+k)).trans (Nat.mul_le_mul_left _ ih)
  have h2 : s.N j ≤ tower (j+12*P.M) := by
    apply pow_mono
    apply le_trans (Nat.le_of_succ_le (P.span t j))
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  exact (P.slow.2.1 h2).trans ((h1 _).trans
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^P.M)).trans
      (P.lower j))))

lemma upper_bound (ha : (P.grid t).Bounds (Allowance.sparse t).size a) :
    Grows a F := by
  let s := P.grid t
  let v := Allowance.sparse t
  have hp := P.pos 0
  refine ⟨14*P.constant,by unfold constant; positivity,fun n => ?_⟩
  let j := s.level n
  have hu : a n ≤ 14*(n+1)^2 * s.H j := by
    rcases ha.1 n with hh|⟨hh,hl⟩
    · exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    apply hh.trans
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (v.size_pos j) 2)
    calc
      _ = 14*s.A j*(s.N j*v.size j^2) := by ring
      _ ≤ 14*s.A j*(s.A j*s.H j) := Nat.mul_le_mul_left _ (P.size_upper t j)
      _ = 14*s.A j^2*s.H j := by ring
      _ ≤ 14*((n+1)*v.size j)^2 * s.H j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _))
      _ = _ := by ring
  apply hu.trans
  apply (Nat.mul_le_mul_left _ (P.close_at_start t n)).trans
  exact le_of_eq (by ring)

lemma lower_bound (ha : (P.grid t).Bounds (Allowance.sparse t).size a) :
    ∀ᶠ j in atTop, let s := P.grid t
      let n := s.N j-1
      a n * F (n+1) ≤ 14*P.other*(Allowance.sparse t).size j ^ 2 * (n+1)^2 := by
  let s := P.grid t
  let v := Allowance.sparse t
  filter_upwards [P.size_lower t] with j hj
  dsimp only
  rw [Nat.sub_add_cancel (s.npos _)]
  apply (Nat.mul_le_mul (ha.2 j).le (P.close_at_end t j)).trans
  calc
    _ = 14*P.other*(s.A j*s.H j)*s.N j := by ring
    _ ≤ 14*P.other*(s.N j*v.size j^2)*s.N j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj)
    _ = _ := by ring

end Parameters
end AGrowth
end
end


/-! ## SlowFinish -/

section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a F : ℕ → ℕ}

lemma quadratic_necessary (ha : ASeq a)
    (hs : Summable (fun n : ℕ => ((n:ℝ)+1)/(a n:ℝ))) :
    ∀ᶠ n : ℕ in atTop, (n+1)^2 < a n := by
  obtain ⟨s,ht⟩ := summable_iff_vanishing_norm.mp hs (1/4:ℝ) (by norm_num)
  filter_upwards [eventually_gt_atTop (2*s.sup id + 2)] with n hn
  let P := Ico (n/2) (n+1)
  have hd : Disjoint P s := by
    apply disjoint_left.mpr
    intro i hi his
    have hl : i ≤ s.sup id := le_sup (f:=id) his
    have := (mem_Ico.mp hi).1
    omega
  have hv := ht P hd
  rw [Real.norm_eq_abs] at hv
  have hp (i : ℕ) : (0:ℝ) < a i := by exact_mod_cast ha.pos _
  have he : (n:ℝ)+1 ≤ 2*P.card := by
    exact_mod_cast (show n+1 ≤ 2*P.card by unfold P; rw [Nat.card_Ico]; omega)
  have hu : (P.card:ℝ)*(((n:ℝ)+1)/(2*a n)) ≤ ∑ i ∈ P, ((i:ℝ)+1)/(a i:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have hn' := hp n
    have hi' := hp i
    have h1 : (n:ℝ)+1 ≤ 2*((i:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(i+1) by omega)
    have h2 : (a i:ℝ) ≤ (a n:ℝ) := by exact_mod_cast ha.1.monotone (by omega : i ≤ n)
    rw [div_le_div_iff₀ (by positivity) hi']
    linarith only [mul_le_mul h1 h2 hi'.le (by positivity)]
  have hj := hu.trans_lt (abs_lt.mp hv).2
  rw [← mul_div_assoc,div_lt_div_iff₀ (mul_pos (by norm_num) (hp _)) (by norm_num)] at hj
  have hx : ((n:ℝ)+1)^2 < a n := by
    nlinarith only [hj,mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ n+1)]
  exact_mod_cast hx


lemma Slow.unbounded (hf : Slow F) (hc : Cost F) : Tendsto F atTop atTop := by
  apply tendsto_atTop.2
  intro R
  have hp : (0:ℝ) < 1/((R:ℝ)+1) := by positivity
  obtain ⟨j,hj⟩ := (hc.tendsto_atTop_zero.eventually (gt_mem_nhds hp)).exists
  have hh := hf.1 (2^j) (by positivity)
  have ht : (R:ℝ)+1 < F (2^j) := by
    apply lt_of_not_ge
    intro hle
    exact hj.not_ge (one_div_le_one_div_of_le (by positivity) hle)
  filter_upwards [eventually_ge_atTop (2^j)] with n hn
  have : R+1 < F (2^j) := by exact_mod_cast ht
  exact (show R ≤ F (2^j) by omega).trans (hf.2.1 hn)

/-- The root-weight lower law is optimal up to an arbitrarily slow divergence. -/
theorem slow_example (hf : Slow F) (hc : Cost F)
    {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    ∃ a, Standard a ∧ Grows a F ∧
      ∀ C M : ℕ, ∃ n ≥ M, C*(a n*F (n+1)) < (n+1)^2*g n := by
  obtain ⟨P⟩ := parameters hf hc
  choose T hT using fun k : ℕ => eventually_atTop.mp
    ((eventually_gt_atTop k).and (hg.eventually
      (eventually_gt_atTop (k*(14*P.other*(2^(10+k/2))^2)))))
  let v := Allowance.sparse T
  let s := P.grid T
  obtain ⟨a,ha,ht⟩ := s.padded (P.affordable T) v.credit
  refine ⟨a,standard_iff.mpr ha,P.upper_bound T ht,?_⟩
  intro C M
  obtain ⟨L,hL⟩ := eventually_atTop.mp (P.lower_bound T ht)
  let k := max L (max C M)
  let j := T k
  let n := s.N j - 1
  have hk : k < j := (hT k _ le_rfl).1
  have hj : j ≤ n := s.last_large j
  have hx : L ≤ j := by unfold k at hk; omega
  have hM : M ≤ n := by unfold k at hk; omega
  have hC : C ≤ k := by unfold k; omega
  have hg' : C*(14*P.other*v.size j^2) < g n := by
    apply lt_of_le_of_lt _ (hT k n hj).2
    exact Nat.mul_le_mul hC (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Allowance.sparse_le T k) _))
  refine ⟨n,hM,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left C (hL j hx))
  rw [← mul_assoc,mul_comm]
  exact Nat.mul_lt_mul_of_pos_left hg' (by positivity)

/-- Even the classical series of the actual sequence can fail to converge
under every admissible slowly growing ceiling. -/
theorem failure_of_series (hf : Slow F) :
    (∃ a, Standard a ∧ Grows a F ∧
       (∀ C M : ℕ, ∃ n ≥ M, C*a n < (n+1)^2) ∧
       ¬ Summable (fun n : ℕ => ((n:ℝ)+1)/(a n:ℝ))) ↔
    Summable (fun j : ℕ => 1/(F (2^j):ℝ)) := by
  constructor
  · rintro ⟨a,ha,hg,_⟩
    exact necessary hf.rate hf.2.1 (standard_iff.mp ha) hg
  intro hc
  obtain ⟨a,ha,hg,hl⟩ := slow_example hf hc (hf.unbounded hc)
  have ht (C M : ℕ) : ∃ n ≥ M, C*a n < (n+1)^2 := by
    obtain ⟨n,hn,h⟩ := hl C M
    rw [← mul_assoc] at h
    have hh := h.trans_le (Nat.mul_le_mul_left _ (hf.2.1 (Nat.le_succ n)))
    exact ⟨n,hn,lt_of_mul_lt_mul_right hh (Nat.zero_le _)⟩
  refine ⟨a,ha,hg,ht,?_⟩
  intro hs
  obtain ⟨M,hM⟩ := eventually_atTop.mp (quadratic_necessary (standard_iff.mp ha) hs)
  obtain ⟨n,hn,hh⟩ := ht 1 M
  rw [one_mul] at hh
  exact hh.not_ge (hM n hn).le

theorem slow_optimum (hf : Slow F) (hc : Cost F)
    {g : ℕ → ℕ} (hm : Monotone g) :
    (∀ a, Standard a → Grows a F →
      ∀ᶠ n : ℕ in atTop, (n+1)^2*g n < a n*F (n+1)) ↔ BddAbove (Set.range g) := by
  constructor
  · intro h
    by_contra hn
    have ht : Tendsto g atTop atTop := tendsto_atTop.2 (fun R => by
      have ht : ∃ n, R < g n := by
        by_contra! hh
        exact hn ⟨R,by rintro _ ⟨n,rfl⟩; exact hh n⟩
      obtain ⟨n,hr⟩ := ht
      filter_upwards [eventually_ge_atTop n] with m hm'
      exact hr.le.trans (hm hm'))
    obtain ⟨a,ha,hg,hl⟩ := slow_example hf hc ht
    obtain ⟨M,hM⟩ := eventually_atTop.mp (h a ha hg)
    obtain ⟨n,hn,hlt⟩ := hl 1 M
    rw [one_mul] at hlt
    exact (hM n hn).not_ge hlt.le
  rintro ⟨B,hB⟩ a ha hg
  filter_upwards [slow_law hf ha hg B] with n hn
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (show g n ≤ B from hB ⟨n,rfl⟩)).trans_lt hn

end AGrowth
end
end


/-! ## Iterated -/

section
open Filter Finset
noncomputable section
namespace AGrowth

lemma bits_square {n : ℕ} (hn : 0 < n) : bits (n^2) ≤ 2*bits n := by
  apply from_bits (by positivity)
  rw [mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (bits_bound _) (by decide)

lemma bits_subsquare {n : ℕ} (hn : 0 < n) : bits (n^2) ≤ bits n ^ 2 := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he|he
  · rw [←he]; decide
  have h1 : 2 ≤ bits n := (show 2 ≤ bits 2 by decide).trans (bits_mono he)
  exact (bits_square hn).trans (by rw [sq]; exact Nat.mul_le_mul_right _ h1)

lemma iterated_squares (k : ℕ) {p : ℝ} (hp : 1 < p) :
    let F := repeatLog (logPower p) k
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → F (n^2) ≤ D * F n := by
  induction k with
  | zero =>
    let D := ⌈(2:ℝ)^p⌉₊
    have hp' : 0 ≤ p := by linarith
    refine ⟨D,Nat.ceil_pos.mpr (by positivity),fun n hn => ?_⟩
    change logPower p (n^2) ≤ D * logPower p n
    apply Nat.ceil_le.mpr
    have h1 : (bits (n^2):ℝ) ≤ 2*(bits n:ℝ) := by exact_mod_cast bits_square hn
    apply (Real.rpow_le_rpow (by positivity) h1 hp').trans
    rw [Real.mul_rpow (by norm_num) (by positivity),Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  | succ k ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨2*D,by positivity,fun n hn => ?_⟩
    have ht := (repeatLog_mono (logPower_mono hp) k (bits_subsquare hn)).trans
      (h _ (bits_pos _))
    apply (Nat.mul_le_mul (bits_square hn) ht).trans
    exact le_of_eq (by rw [repeatLog,stepLog]; ring)

lemma log_slow (k : ℕ) {p : ℝ} (hp : 1 < p) :
    Slow (repeatLog (logPower p) k) := by
  obtain ⟨D,hD,h⟩ := iterated_squares k hp
  refine ⟨repeatLog_pos (fun n _ => logPower_pos p n) k, repeatLog_mono (logPower_mono hp) k,
    D,hD,fun j => ?_⟩
  rw [tower_sq]
  exact h _ (tower_pos _)

theorem iterated_oscillation (k : ℕ) (p : ℝ) :
    (∃ a, Standard a ∧ Grows a (repeatLog (logPower p) k) ∧
       (∀ C M : ℕ, ∃ n ≥ M, C*a n < (n+1)^2) ∧
       ¬ Summable (fun n : ℕ => ((n:ℝ)+1)/(a n:ℝ))) ↔ 1 < p := by
  constructor
  · rintro ⟨a,ha,hg,_⟩
    exact (iterated_log_threshold k p).mp ⟨a,standard_iff.mp ha,hg⟩
  intro hp
  exact (failure_of_series (log_slow k hp)).mpr
    ((repeatLog_cost (fun n _ => logPower_pos p n) (logPower_mono hp) k).mpr
      (logPower_cost hp))

theorem iterated_optimum (k : ℕ) {p : ℝ} (hp : 1 < p)
    {g : ℕ → ℕ} (hm : Monotone g) :
    let F := repeatLog (logPower p) k
    (∀ a, Standard a → Grows a F →
      ∀ᶠ n : ℕ in atTop, (n+1)^2*g n < a n*F (n+1)) ↔ BddAbove (Set.range g) :=
  slow_optimum (log_slow k hp) ((repeatLog_cost (fun n _ => logPower_pos p n)
    (logPower_mono hp) k).mpr (logPower_cost hp)) hm

end AGrowth
end
end


/-! ## ResetFrame -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth.Reset

def D (m : ℕ) := 2^24*m^3
def stop (m : ℕ) := 2^(32*m^2)

lemma D_bounds {m : ℕ} (hm : 0 < m) :
    2^24 ≤ D m ∧ D m ≤ stop m := by
  refine ⟨Nat.le_mul_of_pos_right _ (pow_pos hm 3),?_⟩
  have ht : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 2 by decide)
  unfold D stop
  calc
    _ ≤ 2^24*((2:ℕ)^m)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(24+m*3) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_mono (by omega)

lemma stop_gt {m : ℕ} (hm : 0 < m) : m < stop m := by
  have ht : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 2 by decide)
  exact Nat.lt_two_pow_self.trans_le (pow_mono (by omega))

def start : ℕ → ℕ
  | 0 => 1
  | j+1 => stop (start j)

lemma start_pos (j : ℕ) : 0 < start j := by
  cases j with
  | zero => decide
  | succ j => exact pow_pos (by decide : (0:ℕ) < 2) _

lemma inc : StrictMono start := strictMono_nat_of_lt_succ fun j => stop_gt (start_pos j)

lemma found (n : ℕ) : ∃ j : ℕ, n < start (j+1) :=
  ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (inc.id_le _)⟩

def level (n : ℕ) := Nat.find (found n)

lemma upper (n : ℕ) : n < start (level n+1) := Nat.find_spec (found n)

lemma level_mono : Monotone level :=
  fun _ _ h => Nat.find_min' _ (h.trans_lt (upper _))

def m (n : ℕ) := start (level n)

lemma mpos (n : ℕ) : 0 < m n := start_pos _
lemma mmono : Monotone m := inc.monotone.comp level_mono
lemma next (n : ℕ) : n < stop (m n) := upper n

lemma lower (n : ℕ) : m n ≤ n+1 := by
  unfold m
  cases h : level n with
  | zero => exact Nat.succ_pos _
  | succ j =>
    have hx : ¬ n < start (j+1) := Nat.find_min (found n) (show j < level n by omega)
    omega

lemma older {i n : ℕ} (h : m i < m n) : stop (m i) ≤ m n :=
  inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp h))

def factor (n : ℕ) : ℕ := (m (n-1))^2

lemma factor_pos (n : ℕ) : 0 < factor n := pow_pos (mpos _) _
lemma factor_mono : Monotone factor :=
  fun _ _ h => Nat.pow_le_pow_left (mmono (Nat.sub_le_sub_right h 1)) _

lemma factor_cap (n : ℕ) (hn : 0 < n) : factor n ≤ n^2 :=
  Nat.pow_le_pow_left ((lower (n-1)).trans (by omega)) _

lemma factor_cheap {j k : ℕ} (h : k < 32*(start j)^2) :
    factor (2^k) ≤ (start j)^2 := by
  have hu : (2:ℕ)^k < start (j+1) :=
    (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))) h
  apply Nat.pow_le_pow_left
  exact inc.monotone (Nat.find_min' _ ((Nat.sub_le _ _).trans_lt hu))

lemma factor_diverges : ¬ Cost factor := by
  intro hs
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs 1 one_pos
  let j := S.sup id + 1
  let u := start j ^ 2
  have hpos : 0 < u := pow_pos (start_pos _) _
  have hl : S.sup id < u := by
    have h1 : j ≤ start j := inc.id_le _
    have h2 : start j ≤ u := by
      simpa using Nat.pow_le_pow_right (start_pos j) (show 1 ≤ 2 by decide)
    exact h1.trans h2
  let P := Ico u (2*u)
  have hd : Disjoint P S := by
    apply disjoint_left.mpr
    intro i hi hi'
    have h1 := (mem_Ico.mp hi).1
    have h2 : i ≤ S.sup id := le_sup (f:=id) hi'
    omega
  have ht := hS P hd
  rw [Real.norm_eq_abs] at ht
  have hu : (0:ℝ) < u := by exact_mod_cast hpos
  apply (abs_lt.mp ht).2.not_ge
  calc
    (1:ℝ) = ∑ _i ∈ P, 1/(u:ℝ) := by
      rw [sum_const,nsmul_eq_mul,show P.card = u by unfold P; rw [Nat.card_Ico]; omega]
      field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hi' := (mem_Ico.mp hi).2
      have hf : factor (2^i) ≤ u := factor_cheap (j := j) (show i < 32*u by omega)
      exact one_div_le_one_div_of_le (by exact_mod_cast factor_pos _) (by exact_mod_cast hf)

end AGrowth.Reset
end
end


/-! ## ResetAnalysis -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth.Reset

def scale (r i : ℕ) : ℝ :=
  max 2 (min (2*((i:ℝ)+1)/r) (16*(stop r:ℝ)/D r))

variable {r : ℕ}

lemma scale_min (r i : ℕ) : 2 ≤ scale r i := le_max_left _ _

lemma scale_mono (r : ℕ) : Monotone (scale r) := by
  intro i j h
  apply max_le_max le_rfl
  apply min_le_min _ le_rfl
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast h) _) (by norm_num))
    (by positivity)

lemma scale_cap (hr : 0 < r) (i : ℕ) : scale r i ≤ 16*(stop r:ℝ)/D r := by
  have hd : (0:ℝ) < D r := by exact_mod_cast lt_of_lt_of_le (by decide) (D_bounds hr).1
  have hl : (D r:ℝ) ≤ stop r := by exact_mod_cast (D_bounds hr).2
  exact max_le ((le_div_iff₀ hd).mpr (by linarith)) (min_le_right _ _)

lemma scale_linear (hr : 0 < r) {i : ℕ} (hi : r ≤ i+1) :
    scale r i ≤ 2*((i:ℝ)+1)/r := by
  have hle : (r:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hi
  exact max_le ((le_div_iff₀ (by positivity : (0:ℝ) < r)).mpr (by linarith)) (min_le_left _ _)

lemma scale_weight (hr : 0 < r) (i : ℕ) :
    2/scale r i ≤ (r:ℝ)*(1/dy i) + (D r:ℝ)/(8*stop r) := by
  have hd : (0:ℝ) < D r := by exact_mod_cast lt_of_lt_of_le (by decide) (D_bounds hr).1
  have hh : (0:ℝ) < stop r := by unfold stop; positivity
  have hi : (0:ℝ) < dy i := by exact_mod_cast dy_pos _
  have hl : (dy i:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast dy_next _
  have ht : min (2*((i:ℝ)+1)/r) (16*(stop r:ℝ)/D r) ≤ scale r i := le_max_right _ _
  apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) ht).trans
  rcases le_total (2*((i:ℝ)+1)/r) (16*(stop r:ℝ)/D r) with h|h
  · rw [min_eq_left h]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [show (2:ℝ)/(2*((i:ℝ)+1)/r) = (r:ℝ)*(1/((i:ℝ)+1)) by field_simp]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hi hl) (by positivity)
  rw [min_eq_right h]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by field_simp; ring)

lemma scale_cost (hr : 0 < r) :
    ∑ i ∈ range (stop r), 2/scale r i ≤ (D r:ℝ)/4 := by
  have ht : (0:ℝ) < stop r := by unfold stop; positivity
  apply le_trans (sum_le_sum (fun i _ => scale_weight hr i))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range]
  have h1 : (stop r:ℝ)*((D r:ℝ)/(8*stop r)) = (D r:ℝ)/8 := by field_simp
  rw [h1]
  have h2 : (r:ℝ)*(∑ i ∈ range (stop r), 1/(dy i:ℝ)) ≤ r*(32*(r:ℝ)^2+1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast dy_sum (32*r^2)
  have h3 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (r:ℝ) ≤ (r:ℝ)^3 := by simpa using pow_le_pow_right₀ h3 (show 1 ≤ 3 by decide)
  unfold D at *
  push_cast
  linarith only [h2,h4,pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

end AGrowth.Reset
end
end


/-! ## ResetRow -/

section
open Finset Filter Topology
noncomputable section
namespace AGrowth.Reset

def modulus (r : ℕ) : ℝ := D r - alpha

lemma mod_pos {r : ℕ} (h : 0 < r) : 1 < modulus r := by
  have hl : (2:ℝ)^24 ≤ D r := by exact_mod_cast (D_bounds h).1
  unfold modulus
  linarith only [hl,alpha_hi]

structure Row (r : ℕ) where
  a : ℕ → ℕ
  x : ℕ → ℕ
  e : ℕ → ℝ
  w : ℕ → ℝ
  inc : StrictMono a
  high : ∀ i, (a i:ℝ) ≤ 182*(D r:ℝ)*((i:ℝ)+1)*scale r i
  low : ∀ i, D r ≤ a i
  rep : ∀ i, (a i:ℝ) = modulus r * x i + e i
  wm : Monotone w
  wp : ∀ i, 2 ≤ w i
  band : ∀ i, 1 ≤ e i*w i ∧ e i*w i < 2
  bill : ∑ i ∈ range (stop r), e i ≤ (D r:ℝ)/4

variable {r : ℕ}

lemma make_row (hr : 0 < r) : Nonempty (Row r) := by
  obtain ⟨f,hf,hbox⟩ := power_scale (scale r) (fun i => by
    have := scale_min r i; linarith) (scale_mono r)
  let w := fun i => unitP^(f i)
  have hmon : Monotone w := fun _ _ h => pow_le_pow_right₀ unitP_lo.le (hf h)
  have hw (i : ℕ) : 2 ≤ w i := (scale_min _ _).trans (hbox i).1
  have hw' (i : ℕ) : 0 < w i := by linarith only [hw i]
  choose x k hx using fun i => pick_pell i (f i)
  let e := fun i => alpha*x i - k i
  have hb (i : ℕ) : 1 ≤ e i*w i ∧ e i*w i < 2 := (hx i).2.2
  have he (i : ℕ) : 0 < e i := pos_of_mul_pos_left
    (zero_lt_one.trans_le (hb i).1) (hw' _).le
  have he' (i : ℕ) : e i < 1 :=
    lt_of_mul_lt_mul_right ((hb i).2.trans_le (by rw [one_mul]; exact hw i)) (hw' _).le
  have hlo (i : ℕ) : 16*((i:ℝ)+1)*w i ≤ 2*alpha*x i := (hx i).1
  have hhi (i : ℕ) : 2*alpha*x i ≤ (16*((i:ℝ)+1)+10)*w i := (hx i).2.1
  have hxmono : StrictMono x := by
    intro i j hij
    have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hlt : 2*alpha*x i < 2*alpha*x j := by
      calc
        _ ≤ (16*((i:ℝ)+1)+10)*w i := hhi i
        _ < 16*((j:ℝ)+1)*w i := mul_lt_mul_of_pos_right (by linarith) (hw' i)
        _ ≤ 16*((j:ℝ)+1)*w j := mul_le_mul_of_nonneg_left (hmon hij.le) (by positivity)
        _ ≤ _ := hlo j
    exact_mod_cast lt_of_mul_lt_mul_left hlt (by linarith [alpha_lo])
  let a := fun i => D r*x i - k i
  have hd : (2:ℝ)^24 ≤ D r := by exact_mod_cast (D_bounds hr).1
  have hq := mod_pos hr
  have hq' : 0 < modulus r := by linarith
  have rep (i : ℕ) : (a i:ℝ) = modulus r*x i + e i := by
    have ht : (k i:ℝ) ≤ (D r:ℝ)*x i := by
      have hu := mul_le_mul_of_nonneg_right (show alpha ≤ (D r:ℝ) by linarith only [hd,alpha_hi])
        (Nat.cast_nonneg (α := ℝ) (x i))
      have h := he i
      unfold e at h
      linarith
    have hle : k i ≤ D r*x i := by exact_mod_cast ht
    unfold a modulus e
    rw [Nat.cast_sub hle,Nat.cast_mul]
    ring
  refine ⟨⟨a,x,e,w,?_,?_,?_,rep,hmon,hw,hb,?_⟩⟩
  · intro i j hij
    have hlt : (x i:ℝ)+1 ≤ x j := by exact_mod_cast hxmono hij
    have ht : (a i:ℝ) < a j := by
      rw [rep,rep]
      linarith only [mul_le_mul_of_nonneg_left hlt hq'.le,hq,he' i,he j]
    exact_mod_cast ht
  · intro i
    have hh : (x i:ℝ) ≤ 182*((i:ℝ)+1)*scale r i := by
      calc
        _ ≤ 2*alpha*x i := le_mul_of_one_le_left (by positivity) (by linarith [alpha_lo])
        _ ≤ (16*((i:ℝ)+1)+10)*w i := hhi i
        _ ≤ (26*((i:ℝ)+1))*(7*scale r i) :=
          mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) i]) (hbox i).2
            (hw' _).le (by positivity)
        _ = _ := by ring
    have h1 : (a i:ℝ) ≤ (D r:ℝ)*x i := by exact_mod_cast (Nat.sub_le (D r*x i) (k i))
    exact h1.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by ring)))
  · intro i
    have h1 := mul_le_mul (show (16:ℝ) ≤ 16*((i:ℝ)+1) by
      linarith [Nat.cast_nonneg (α := ℝ) i]) (hw i) (by norm_num) (by positivity)
    have h2 : (2:ℝ) ≤ x i := by
      linarith only [h1,hlo i,mul_le_mul_of_nonneg_right alpha_hi (Nat.cast_nonneg (α := ℝ) (x i))]
    have ht : (D r:ℝ) ≤ a i := by
      rw [rep]
      have h3 := mul_le_mul_of_nonneg_left h2 hq'.le
      unfold modulus at *
      linarith only [h3,hd,alpha_hi,he i]
    exact_mod_cast ht
  apply le_trans _ (scale_cost hr)
  apply sum_le_sum
  intro i _
  have hp : 0 < scale r i := by linarith only [scale_min r i]
  exact ((le_div_iff₀ (hw' i)).mpr (hb i).2.le).trans
    (div_le_div_of_nonneg_left (by norm_num) hp (hbox i).1)

end AGrowth.Reset
end
end


/-! ## ResetValues -/

section
open Finset Filter
noncomputable section
namespace AGrowth.Reset

def row (r : ℕ) (h : 0 < r) : Row r := Classical.choice (make_row h)

def value (i : ℕ) := (row (m i) (mpos i)).a i

lemma match_value {r i : ℕ} (hr : 0 < r) (h : m i = r) :
    value i = (row r hr).a i := by
  subst r
  rfl

lemma Dpos {r : ℕ} (h : 0 < r) : 0 < D r := by unfold D; positivity

lemma value_pos (i : ℕ) : 0 < value i :=
  (Dpos (mpos i)).trans_le ((row _ (mpos i)).low i)

lemma value_cap (i : ℕ) : value i ≤ 2912*(i+1)*stop (m i) := by
  have hp : (0:ℝ) < D (m i) := by exact_mod_cast Dpos (mpos i)
  have ht : (value i:ℝ) ≤ 2912*((i:ℝ)+1)*stop (m i) := by
    apply ((row _ (mpos i)).high i).trans
    apply (mul_le_mul_of_nonneg_left (scale_cap (mpos i) i) (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  exact_mod_cast ht

lemma value_grows : Grows value factor := by
  refine ⟨364*2^24,by decide,fun i => ?_⟩
  have hp : (0:ℝ) < m i := by exact_mod_cast mpos i
  have ht : (value i:ℝ) ≤ 364*(2:ℝ)^24*((i:ℝ)+1)^2*(m i:ℝ)^2 := by
    apply ((row _ (mpos i)).high i).trans
    apply (mul_le_mul_of_nonneg_left (scale_linear (mpos i) (lower i)) (by positivity)).trans
    exact le_of_eq (by unfold D; push_cast; field_simp; ring)
  exact_mod_cast ht

lemma old_index {i r : ℕ} (h : m i < start r) : i < start r :=
  (next i).trans_le (inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp h)))

lemma old_bound {i n : ℕ} (h : m i < m n) : value i ≤ 2912*(m n)^2 := by
  have ht := older h
  apply (value_cap i).trans
  rw [sq,←mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((next i).trans_le ht)) ht

lemma value_increases : StrictMono value := by
  intro i n hin
  rcases lt_or_eq_of_le (mmono hin.le) with h|h
  · apply (old_bound h).trans_lt
    apply lt_of_lt_of_le _ ((row _ (mpos n)).low n)
    have hp := mpos n
    have hl : 2912 < 2^24 * m n := by
      have h1 := Nat.le_mul_of_pos_right (2^24) hp
      omega
    unfold D
    rw [pow_succ' (m n) 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hl (pow_pos hp 2)
  rw [match_value (mpos n) h]
  exact (row _ (mpos n)).inc hin

def residual (n i : ℕ) : ℝ :=
  if m i = m n then (row _ (mpos n)).e i else value i

def coeff (n i : ℕ) : ℕ :=
  if m i = m n then (row _ (mpos n)).x i else 0

lemma representation (n i : ℕ) :
    (value i:ℝ) = modulus (m n)*(coeff n i:ℝ) + residual n i := by
  unfold coeff residual
  split_ifs with h
  · rw [match_value (mpos n) h]
    exact (row _ (mpos n)).rep i
  simp

lemma Row.epos {r : ℕ} (u : Row r) (i : ℕ) : 0 < u.e i :=
  pos_of_mul_pos_left (zero_lt_one.trans_le (u.band i).1)
    ((by norm_num : (0:ℝ) ≤ 2).trans (u.wp i))

lemma residual_lower {i n : ℕ} (h : i ≤ n) :
    1 ≤ residual n i * (row _ (mpos n)).w n := by
  let u := row _ (mpos n)
  unfold residual
  split_ifs
  · exact (u.band i).1.trans (mul_le_mul_of_nonneg_left (u.wm h) (u.epos i).le)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ value i from value_pos i))
    (le_trans (by norm_num) (u.wp n))

lemma residual_positive (n i : ℕ) : 0 < residual n i := by
  unfold residual
  split_ifs
  · exact (row _ (mpos n)).epos _
  exact_mod_cast value_pos i

end AGrowth.Reset
end
end


/-! ## ResetResult -/

section
open Finset Filter
noncomputable section
namespace AGrowth.Reset

lemma old_cost (s : Finset ℕ) (n : ℕ) :
    ∑ i ∈ s, (if i < m n then 2912*(m n:ℝ)^2 else 0) ≤ (D (m n):ℝ)/4 := by
  have hc : (s.filter (fun i => i < m n)).card ≤ m n := by
    apply le_trans _ (card_range (m n)).le
    exact card_le_card (fun _ h => mem_range.mpr (mem_filter.mp h).2)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    ((s.filter (fun i => i < m n)).card:ℝ) ≤ m n) (by positivity)).trans
  unfold D
  push_cast
  linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) (m n)) 3]

lemma residual_small {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) :
    ∑ i ∈ s, residual n i < modulus (m n) := by
  let u := row _ (mpos n)
  have hu : s ⊆ range (stop (m n)) := hs.trans (range_mono (next n).le)
  have h1 := add_le_add ((sum_le_sum_of_subset_of_nonneg hu
    (fun i _ _ => (u.epos i).le)).trans u.bill) (old_cost s n)
  rw [←sum_add_distrib] at h1
  have h2 : (2:ℝ)^24 ≤ D (m n) := by exact_mod_cast (D_bounds (mpos n)).1
  have h3 : (D (m n):ℝ)/4+(D (m n):ℝ)/4 < modulus (m n) := by
    unfold modulus
    linarith only [h2,alpha_hi]
  apply lt_of_le_of_lt _ (h1.trans_lt h3)
  apply sum_le_sum
  intro i hi
  unfold residual
  split_ifs with he ht
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_right le_rfl
  · have hlt := lt_of_le_of_ne (mmono (mem_range.mp (hs hi)).le) he
    exact le_add_of_nonneg_of_le (u.epos i).le (by exact_mod_cast old_bound hlt)
  have hlt := lt_of_le_of_ne (mmono (mem_range.mp (hs hi)).le) he
  have hsm : i < m n := old_index (r := level n) hlt
  contradiction

lemma reset_standard : Standard value := by
  refine ⟨value_increases,value_pos,?_⟩
  intro n s hs he
  have hne : s.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at he
    exact (value_pos n).ne he
  have hcard : 2 ≤ s.card := by
    by_contra! hl
    obtain ⟨i,hi⟩ := hne
    have hsi : s = {i} := by
      ext j
      exact ⟨fun hj => mem_singleton.mpr (card_le_one.mp (by omega) _ hj i hi),
        fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
    rw [hsi,sum_singleton] at he
    exact (value_increases (mem_range.mp (hs hi))).ne he
  let u := row _ (mpos n)
  have hlow : (2:ℝ) ≤ (∑ i ∈ s, residual n i) * u.w n := by
    calc
      _ ≤ (s.card:ℝ) := by exact_mod_cast hcard
      _ = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s, residual n i * u.w n :=
        sum_le_sum (fun i hi => residual_lower (mem_range.mp (hs hi)).le)
      _ = _ := (sum_mul _ _ _).symm
  have hres : residual n n = u.e n := if_pos rfl
  have hlt : residual n n < ∑ i ∈ s, residual n i := by
    rw [hres]
    exact lt_of_mul_lt_mul_right ((u.band n).2.trans_le hlow)
      ((by norm_num : (0:ℝ) ≤ 2).trans (u.wp n))
  have hsum : modulus (m n)*(↑(∑ i ∈ s, coeff n i : ℕ):ℝ) + (∑ i ∈ s, residual n i)
      = modulus (m n)*(coeff n n:ℝ)+residual n n := by
    rw [Nat.cast_sum,mul_sum,←sum_add_distrib,←representation]
    simp_rw [← representation n]
    rw [←Nat.cast_sum,he]
  have hQ : 0 < modulus (m n) := zero_lt_one.trans (mod_pos (mpos n))
  have hj : (↑(∑ i ∈ s, coeff n i : ℕ):ℝ) < coeff n n :=
    lt_of_mul_lt_mul_left (by linarith only [hsum,hlt]) hQ.le
  have hj' : (∑ i ∈ s, coeff n i) + 1 ≤ coeff n n := by
    have : (∑ i ∈ s, coeff n i) < coeff n n := by exact_mod_cast hj
    omega
  have hn : (↑(∑ i ∈ s, coeff n i : ℕ):ℝ) + 1 ≤ coeff n n := by exact_mod_cast hj'
  linarith only [mul_le_mul_of_nonneg_left hn hQ.le,residual_small hs,
    residual_positive n n,hsum]

/-- A nondecreasing positive multiplier bounded by n² already permits failure
of the summability condition. Thus the upper growth hypothesis is substantive. -/
theorem quartic_counterexample :
    ∃ (F a : ℕ → ℕ), Monotone F ∧ (∀ n, 0 < n → 0 < F n ∧ F n ≤ n^2) ∧
      Standard a ∧ Grows a F ∧ ¬ Summable (fun j : ℕ => 1 / (F (2^j):ℝ)) :=
  ⟨factor,value,factor_mono,fun n hn => ⟨factor_pos _,factor_cap n hn⟩,
    reset_standard,value_grows,factor_diverges⟩

end AGrowth.Reset
end
end


/-! ## Dependency audit -/

#print axioms AGrowth.standard_iff
#print axioms AGrowth.ASeq.scarce
#print axioms AGrowth.fit_of_cheap
#print axioms AGrowth.no_small_fit
#print axioms AGrowth.some_expensive
#print axioms AGrowth.cost_of_finite_phase
#print axioms AGrowth.normalize
#print axioms AGrowth.bounded_gaps
#print axioms AGrowth.correction_group
#print axioms AGrowth.completion
#print axioms AGrowth.necessary
#print axioms AGrowth.construct_both
#print axioms AGrowth.condensation
#print axioms AGrowth.criterion
#print axioms AGrowth.criterion_both
#print axioms AGrowth.problem_I_regular
#print axioms AGrowth.no_quadratic_log
#print axioms AGrowth.iterated_log_threshold
#print axioms AGrowth.density_criterion
#print axioms AGrowth.thin_points
#print axioms AGrowth.density_threshold
#print axioms AGrowth.prescribe
#print axioms AGrowth.prescribed_gaps
#print axioms AGrowth.extract_rotation
#print axioms AGrowth.finite_phase_weights
#print axioms AGrowth.weighted_obstruction
#print axioms AGrowth.slope_series
#print axioms AGrowth.slope_obstruction
#print axioms AGrowth.problem_I
#print axioms AGrowth.sharp_problem_I
#print axioms AGrowth.root_series
#print axioms AGrowth.lower_law
#print axioms AGrowth.Schedule.padded
#print axioms AGrowth.power_series
#print axioms AGrowth.conjugate_law
#print axioms AGrowth.exponent_example
#print axioms AGrowth.optimal_exponent
#print axioms AGrowth.arbitrary_factor
#print axioms AGrowth.sharp_factor
#print axioms AGrowth.Slow.rate
#print axioms AGrowth.slow_law
#print axioms AGrowth.slow_example
#print axioms AGrowth.failure_of_series
#print axioms AGrowth.slow_optimum
#print axioms AGrowth.iterated_oscillation
#print axioms AGrowth.iterated_optimum
#print axioms AGrowth.Reset.quartic_counterexample
