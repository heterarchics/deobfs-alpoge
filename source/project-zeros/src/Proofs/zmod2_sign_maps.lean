import Mathlib
import Proofs.hecke_character_lseries

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

private def zmod2_to_units_sign (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def Z_F_family (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def complex_sign_to_zmod2 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem zmod2_exhaustive (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem field_additive_split (a b : ZMod 2) : Z_F_family (a + b) = Z_F_family a * Z_F_family b := by
  rcases zmod2_exhaustive a with rfl | rfl <;> rcases zmod2_exhaustive b with rfl | rfl <;>
    simp [Z_F_family]
  all_goals decide

private theorem zmod2_sign_sum_to_product (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    Z_F_family (∑ i ∈ s, t i) = ∏ i ∈ s, Z_F_family (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Z_F_family]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, field_additive_split, ih]

private theorem units_sign_map_additive (ι : Type*) (v w : ι → ZMod 2) :
    zmod2_to_units_sign ι (v + w) = zmod2_to_units_sign ι v * zmod2_to_units_sign ι w := by
  funext i
  simp only [zmod2_to_units_sign, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem units_sign_map_zero (ι : Type*) : zmod2_to_units_sign ι 0 = 1 := by
  funext i
  simp [zmod2_to_units_sign]

private theorem complex_sign_roundtrip (z : ℂ) (hz : z = 1 ∨ z = -1) : Z_F_family (complex_sign_to_zmod2 z) = z := by
  rcases hz with rfl | rfl
  · simp [Z_F_family, complex_sign_to_zmod2]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [Z_F_family, complex_sign_to_zmod2, this]

private theorem complex_sign_product_to_zmod2_sum (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    complex_sign_to_zmod2 (a * b) = complex_sign_to_zmod2 a + complex_sign_to_zmod2 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [complex_sign_to_zmod2, h1]
  all_goals decide

private theorem subgroup_units_hom_image_is_pm_one (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | zmod2_to_units_sign ι v ∈ S}
  add_mem' := by
    intro v w boolean_component_weight hw
    simp only [Set.mem_ofPred_eq] at *
    rw [units_sign_map_additive]
    exact S.mul_mem boolean_component_weight hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, units_sign_map_zero]
    exact S.one_mem
  smul_mem' := by
    intro c v boolean_component_weight
    rcases zmod2_exhaustive c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, units_sign_map_zero]
      exact S.one_mem
    · simpa using boolean_component_weight

private noncomputable def product_over_j (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  complex_sign_to_zmod2 (f x : ℂ)

private theorem log_mul_additive_sign_maps_zeta_bounds (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    product_over_j ι S f (x * y) = product_over_j ι S f x + product_over_j ι S f y := by
  simp only [product_over_j, map_mul, Units.val_mul]
  exact complex_sign_product_to_zmod2_sum _ _ (subgroup_units_hom_image_is_pm_one ι S f x) (subgroup_units_hom_image_is_pm_one ι S f y)

private theorem log_one_eq_zero_sign_maps_zeta_bounds (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    product_over_j ι S f 1 = 0 := by
  simp [product_over_j, complex_sign_to_zmod2]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := product_over_j ι S f ⟨zmod2_to_units_sign ι w, w.2⟩
  map_add' v w := by
    have e : (⟨zmod2_to_units_sign ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨zmod2_to_units_sign ι v, v.2⟩ * ⟨zmod2_to_units_sign ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, units_sign_map_additive, Subgroup.coe_mul])
    rw [e, log_mul_additive_sign_maps_zeta_bounds]
  map_smul' c w := by
    rcases zmod2_exhaustive c with rfl | rfl
    · have e : (⟨zmod2_to_units_sign ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [units_sign_map_zero])
      rw [e, log_one_eq_zero_sign_maps_zeta_bounds, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem factors_through_finite_product {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with v_def_2
  have boolean_component_weight : zmod2_to_units_sign ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [zmod2_to_units_sign, v, h]
    · simp [zmod2_to_units_sign, v, h]
  have h_mem_set_3 : v ∈ W ι S := by
    show zmod2_to_units_sign ι v ∈ S
    rw [boolean_component_weight]
    exact x.2
  have theta_diff_eq : (⟨zmod2_to_units_sign ι v, h_mem_set_3⟩ : S) = x := Subtype.ext boolean_component_weight
  have key : g v = product_over_j ι S f x := by
    have h := congrArg (fun F => F ⟨v, h_mem_set_3⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show product_over_j ι S f ⟨zmod2_to_units_sign ι v, h_mem_set_3⟩ = product_over_j ι S f x
    rw [theta_diff_eq]
  have h_eval_product : ∀ i, Z_F_family (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [Z_F_family, v, h]
    · simp [Z_F_family, v, h]
  calc (f x : ℂ) = Z_F_family (product_over_j ι S f x) := (complex_sign_roundtrip _ (subgroup_units_hom_image_is_pm_one ι S f x)).symm
    _ = Z_F_family (g v) := by rw [key]
    _ = Z_F_family (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, Z_F_family (v i * g (fun j => if i = j then 1 else 0)) := zmod2_sign_sum_to_product ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), Z_F_family (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases zmod2_exhaustive (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [Z_F_family]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => h_eval_product i)

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
