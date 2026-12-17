import Mathlib
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_scheme_properties
import Background.scheme_structure_morphism
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_lcm_bound
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem locally_principal_ideal.ideal_cancellation_power {Y : Scheme.{u}}
    {F B B' : Y.IdealSheafData} (hF : locally_principal_ideal F) (n : ℕ)
    (h : F ^ n * B ≤ F ^ n * B') : B ≤ B' :=
  (hF.pow n).ideal_sheaf_mul_cancellation_le h

theorem ideal_prod_comap {X Y : Scheme.{u}} (π : Y ⟶ X) (f : ℕ → X.IdealSheafData) (m : ℕ) :
    (((List.range m).map f).prod).comap π =
      ((List.range m).map (fun j => (f j).comap π)).prod := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]
    simp

private theorem ideal_prod_monotone {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j ≤ g j) →
      ((List.range m).map f).prod ≤ ((List.range m).map g).prod := fun _ h =>
  List.prod_le_prod' fun j hj => h j (List.mem_range.mp hj)

private theorem ideal_prod_congruence {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ m : ℕ, (∀ j, j < m → f j = g j) →
      ((List.range m).map f).prod = ((List.range m).map g).prod := fun _ h =>
  congrArg List.prod (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem ideal_prod_factorization {X : Scheme.{u}} (F : X.IdealSheafData)
    (G : ℕ → X.IdealSheafData) (w c : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map (fun j => (F ^ (w j) * G j) ^ (c j))).prod =
      F ^ (∑ j ∈ Finset.range n, w j * c j) *
        ((List.range n).map (fun j => G j ^ (c j))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_append, List.prod_append,
      ih, Finset.sum_range_succ, pow_add]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      ← pow_mul]
    rw [mul_mul_mul_comm]

theorem comap_ideal_power_bound (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {P P₁ : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] [IsLocallyNoetherian P₁]
    (π : P₁ ⟶ P) [LocallyOfFiniteType (π ≫ p)] (p₁ : P₁ ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p₁] (hp₁ : p₁ = π ≫ p)
    (Z : P.IdealSheafData) (E : List P.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E)
    (hπ : normalized_blowup π Z) (A : P.IdealSheafData) (m : ℕ) (hA : A ≤ Z ^ m) (u : ℕ) :
    (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p A m u).comap π ≤
      ideal_sheaf_data_comap π Z ^ u *
        ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p₁ (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA) m u := by
  subst hp₁
  refine le_trans (Scheme.IdealSheafData.comap_iSup_x π
    (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterated_integral_closure k p j A ^ (c.1 j))).prod)).le
    (iSup_le ?_)
  rintro ⟨c, hc⟩
  refine le_trans (le_of_eq (ideal_prod_comap π
    (fun j => iterated_integral_closure k p j A ^ c j) m)) ?_
  refine le_trans (ideal_prod_monotone _
    (fun j => (ideal_sheaf_data_comap π Z ^ (m - j) *
      iterated_integral_closure k (π ≫ p) j (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA)) ^ c j) m ?_) ?_
  · intro j hj
    refine le_trans (le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.comap_pow
      (iterated_integral_closure k p j A) π (c j))) ?_
    exact pow_le_pow_left'
      (smooth_composition_under_vanishing_conditions k p π Z E morphism_evaluation_at_points hπ A m hA j
        (Nat.le_of_lt hj)) (c j)
  · refine le_trans (le_of_eq (ideal_prod_factorization (ideal_sheaf_data_comap π Z)
      (fun j => iterated_integral_closure k (π ≫ p) j (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA))
      (fun j => m - j) c m)) ?_
    refine mul_le_mul' (pow_le_pow_right_of_le_one' le_top hc) ?_
    exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterated_integral_closure k (π ≫ p) j
        (integral_closure_ideal_ideal_sheaf_smooth_resolution π Z A m hπ hA) ^ (d.1 j))).prod) ⟨c, hc⟩

theorem comap_commutes_with_smooth (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (h : Y ⟶ P) [AlgebraicGeometry.Smooth h]
    (q : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q] (hq : q = h ≫ p)
    (A : P.IdealSheafData) (m u : ℕ) :
    (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p A m u).comap h = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k q (A.comap h) m u := by
  subst hq
  refine le_antisymm ?_ ?_
  · refine le_trans (Scheme.IdealSheafData.comap_iSup_x h
      (fun c : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iterated_integral_closure k p j A ^ (c.1 j))).prod)).le
      (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq (ideal_prod_comap h
      (fun j => iterated_integral_closure k p j A ^ c j) m)) ?_
    refine le_trans (ideal_prod_monotone _
      (fun j => iterated_integral_closure k (h ≫ p) j (A.comap h) ^ c j) m ?_) ?_
    · intro j _
      refine le_of_eq ?_
      show (iterated_integral_closure k p j A ^ c j).comap h
          = iterated_integral_closure k (h ≫ p) j (A.comap h) ^ c j
      rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
        smooth_rank_stratification_comap k p h j A]
    · exact le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j =>
          iterated_integral_closure k (h ≫ p) j (A.comap h) ^ (d.1 j))).prod) ⟨c, hc⟩
  · refine le_trans (le_of_eq (mul_ideal_eq_sup_prod k (h ≫ p) (A.comap h) m u)) (iSup_le ?_)
    rintro ⟨c, hc⟩
    refine le_trans (le_of_eq ?_) (AlgebraicGeometry.Scheme.IdealSheafData.comap_mono h
      (le_iSup (fun d : {c : ℕ → ℕ // u ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
        ((List.range m).map (fun j => iterated_integral_closure k p j A ^ (d.1 j))).prod) ⟨c, hc⟩))
    refine Eq.trans (ideal_prod_congruence _
      (fun j => (iterated_integral_closure k p j A ^ c j).comap h) m ?_)
      (ideal_prod_comap h (fun j => iterated_integral_closure k p j A ^ c j) m).symm
    intro j _
    show iterated_integral_closure k (h ≫ p) j (A.comap h) ^ c j
        = (iterated_integral_closure k p j A ^ c j).comap h
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, smooth_rank_stratification_comap k p h j A]

end ideal_sheaf_smooth_resolution
