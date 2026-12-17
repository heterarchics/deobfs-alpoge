import Mathlib
import Background.toric_affine_patch_morphism
import Background.ideal_sheaf_operations
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_lcm_bound

universe u

open AlgebraicGeometry CategoryTheory

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 {X : Scheme.{u}} {A B C D : X.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  have h : ∀ U : X.affineOpens, (A * C).ideal U ≤ (B * D).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mono (h1 U) (h2 U)
  exact h

private theorem ideal_sheaf_power_anti_monotone {X : Scheme.{u}} (I : X.IdealSheafData) {a b : ℕ}
    (h : b ≤ a) : I ^ a ≤ I ^ b := by
  have hU : ∀ U : X.affineOpens, (I ^ a).ideal U ≤ (I ^ b).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right h
  exact hU

private theorem ideal_sheaf_list_prod_monotone {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ L : List ℕ, (∀ j ∈ L, f j ≤ g j) → (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil =>
      intro _
      exact le_rfl
  | cons a L ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact ideal_sheaf_mul_monotone_ideal_sheaf_smooth_resolution_4 (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem ideal_sheaf_range_one_prod {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) :
    ((List.range 1).map f).prod = f 0 := by
  have h : List.range 1 = [0] := rfl
  rw [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private def fin_extension_to_nat (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) : ℕ :=
  if h : j < m then (t ⟨j, h⟩ : ℕ) else 0

private theorem fin_choice_eval (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) (hj : j < m) :
    fin_extension_to_nat m s t j = (t ⟨j, hj⟩ : ℕ) :=
  dif_pos hj

private theorem sum_le_truncated_sum (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    s ≤ ∑ j ∈ Finset.range m, (m - j) * min (c j) s := by
  by_cases h : ∀ j ∈ Finset.range m, c j ≤ s
  · refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
    intro j hj
    rw [min_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hjs⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : 1 ≤ m - j := by omega
    have log_height_bound_2 : s ≤ (m - j) * min (c j) s := by
      have exists_orthogonal_nilpotent_element : min (c j) s = s := min_eq_right (le_of_lt hjs)
      rw [exists_orthogonal_nilpotent_element]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (m - j) * s := Nat.mul_le_mul h1 (le_refl s)
    refine le_trans log_height_bound_2 (Finset.single_le_sum
      (f := fun j : ℕ => (m - j) * min (c j) s) ?_ hj)
    intro i _
    exact Nat.zero_le _

theorem prod_pow_le_multiplicity_bound (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    ((List.range m).map (fun j => iterated_integral_closure k p j I ^ c j)).prod ≤
      ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s := by
  rw [mul_ideal_eq_sup_prod]
  exact le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
    ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod) ⟨c, hc⟩

private theorem multiplicity_bound_as_sup (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s =
      ⨆ t : {t : Fin m → Fin (s + 1) //
          s ≤ ∑ j ∈ Finset.range m, (m - j) * fin_extension_to_nat m s t j},
        ((List.range m).map
          (fun j => iterated_integral_closure k p j I ^ fin_extension_to_nat m s t.1 j)).prod := by
  rw [mul_ideal_eq_sup_prod]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨c, hc⟩
    have hex : ∀ j : ℕ, j < m →
        fin_extension_to_nat m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j
          = min (c j) s := fun j hj => fin_choice_eval m s _ j hj
    have h_sum_bound_17 : s ≤ ∑ j ∈ Finset.range m, (m - j) *
        fin_extension_to_nat m s (fun i : Fin m =>
          (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j := by
      refine le_trans (sum_le_truncated_sum m s c hc) (le_of_eq (Finset.sum_congr rfl ?_))
      intro j hj
      rw [hex j (Finset.mem_range.mp hj)]
    have H_product_rule : ((List.range m).map (fun j => iterated_integral_closure k p j I ^ c j)).prod ≤
        ((List.range m).map (fun j => iterated_integral_closure k p j I ^
          fin_extension_to_nat m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j)).prod := by
      refine ideal_sheaf_list_prod_monotone _ _ (List.range m) fun j hj => ?_
      rw [hex j (List.mem_range.mp hj)]
      exact ideal_sheaf_power_anti_monotone _ (min_le_left _ _)
    exact le_iSup_of_le ⟨_, h_sum_bound_17⟩ H_product_rule
  · rintro ⟨t, ht⟩
    exact le_iSup_of_le ⟨fin_extension_to_nat m s t, ht⟩ le_rfl

theorem ideal_pow_le_self {X : Scheme.{u}} (I : X.IdealSheafData) {c : ℕ}
    (hc : 1 ≤ c) : I ^ c ≤ I := by
  have h : ∀ U : X.affineOpens, (I ^ c).ideal U ≤ I.ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (by omega)
  exact h

theorem multiplicity_bound_one_one (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I 1 1 = I := by
  rw [mul_ideal_eq_sup_prod]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c 0 := by simpa using hc
    have key : ((List.range 1).map (fun j => iterated_integral_closure k p j I ^ c j)).prod ≤ I := by
      rw [ideal_sheaf_range_one_prod]
      exact ideal_pow_le_self I hc1
    exact key
  · have key : I ≤ ((List.range 1).map
        (fun j => iterated_integral_closure k p j I ^ ((fun _ : ℕ => 1) j))).prod := by
      rw [ideal_sheaf_range_one_prod]
      exact le_of_eq (pow_one I).symm
    exact le_trans key (le_iSup
      (fun c : {c : ℕ → ℕ // 1 ≤ ∑ j ∈ Finset.range 1, (1 - j) * c j} =>
        ((List.range 1).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod)
      ⟨fun _ => 1, by simp⟩)

theorem multiplicity_one_eq_ideal (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    optimal_ideal_sheaf k p I 1 = I := by
  rw [optimal_ideal_sheaf_unfold, factorial_times_lcm_one_eq_one, multiplicity_bound_one_one]

theorem multiplicity_bound_top_when_empty (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (s : ℕ) (h : ideal_sheaf_vanishing_set I m = (∅ : Set X)) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s = ⊤ := by
  classical
  have hm1 : m - 1 + 1 = m := by omega
  have htop : iterated_integral_closure k p (m - 1) I = ⊤ :=
    empty_order_locus_implies_trivial_truncation k p I (m - 1) (by rw [hm1]; exact h)
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have exponential_inverse_for_level_two : m - (m - 1) = 1 := by omega
  have heq : ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0)
      = (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) :=
    Finset.sum_eq_single (m - 1) (fun b _ hb => by rw [if_neg hb, mul_zero])
      (fun hb => absurd hmem hb)
  have h3 : (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) = s := by simp [exponential_inverse_for_level_two]
  have hsum : s ≤ ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0) :=
    (heq.trans h3).ge
  have H_product_rule : ((List.range m).map (fun j => iterated_integral_closure k p j I ^
      (if j = m - 1 then s else 0))).prod = ⊤ := by
    have h1 : ((List.range m).map (fun j => iterated_integral_closure k p j I ^
        (if j = m - 1 then s else 0))).prod = 1 := by
      refine List.prod_eq_one ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      by_cases hj : j = m - 1
      · subst hj
        rw [htop, ← Scheme.IdealSheafData.one_eq_top, one_pow]
      · rw [if_neg hj, pow_zero]
    rw [h1, Scheme.IdealSheafData.one_eq_top]
  rw [mul_ideal_eq_sup_prod]
  exact top_le_iff.mp (le_trans (le_of_eq H_product_rule.symm)
    (le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod)
      ⟨fun j => if j = m - 1 then s else 0, hsum⟩))

theorem multiplicity_top_when_empty (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (h : ideal_sheaf_vanishing_set I m = (∅ : Set X)) :
    optimal_ideal_sheaf k p I m = ⊤ := by
  rw [optimal_ideal_sheaf_unfold]
  exact multiplicity_bound_top_when_empty k p I hm (factorial_times_lcm m) h

theorem multiplicity_bound_comap_smooth (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m s : ℕ) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k (h ≫ p) (I.comap h) m s = (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s).comap h := by
  rw [multiplicity_bound_as_sup k (h ≫ p) (I.comap h) m s, multiplicity_bound_as_sup k p I m s,
    Scheme.IdealSheafData.comap_iSup_x]
  refine iSup_congr fun t => ?_
  have h_sum_elim_eq : (fun j : ℕ =>
        iterated_integral_closure k (h ≫ p) j (I.comap h) ^ fin_extension_to_nat m s t.1 j)
      = (fun J : X.IdealSheafData => J.comap h) ∘
        (fun j : ℕ => iterated_integral_closure k p j I ^ fin_extension_to_nat m s t.1 j) := by
    funext j
    show iterated_integral_closure k (h ≫ p) j (I.comap h) ^ fin_extension_to_nat m s t.1 j
        = (iterated_integral_closure k p j I ^ fin_extension_to_nat m s t.1 j).comap h
    rw [smooth_rank_stratification_comap k p h j I, Scheme.IdealSheafData.comap_pow]
  rw [Scheme.IdealSheafData.comap_list_prod, List.map_map]
  exact congrArg List.prod
    (congrArg (fun F : ℕ → Y.IdealSheafData => List.map F (List.range m)) h_sum_elim_eq)

theorem multiplicity_comap_smooth_ideal_sheaf_smooth_resolution (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m : ℕ) :
    optimal_ideal_sheaf k (h ≫ p) (I.comap h) m = (optimal_ideal_sheaf k p I m).comap h := by
  rw [optimal_ideal_sheaf_unfold, optimal_ideal_sheaf_unfold]
  exact multiplicity_bound_comap_smooth k p h I m (factorial_times_lcm m)

end ideal_sheaf_smooth_resolution
