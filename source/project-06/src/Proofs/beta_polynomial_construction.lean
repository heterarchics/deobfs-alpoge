module
public import Proofs.specialization_congruence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

namespace beta_polynomial_construction
variable {γ Φ B : Type} {s : ℕ}

abbrev variable_inclusion_map_beta_polynomial_construction : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def extend_polynomial : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (variable_inclusion_map_beta_polynomial_construction (γ := γ) (s := s))).toRingHom

def bool_variable_polynomial (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def index_one_index_type_constructors_3 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  extend_polynomial dl ^ a * (bool_variable_polynomial false * bool_variable_polynomial true) ^ (b + 1)

def index_zero_index_type_constructors_3 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (extend_polynomial dl ^ (a - k) * bool_variable_polynomial (!j) ^ (b + 1) * bool_variable_polynomial j ^ ((b : ℤ) + 1 + z).toNat) * P

def mapped_model_polynomial (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map extend_polynomial

def case_defined_polynomial_family (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (a b : ℕ) (κ : combinatorial_data_structure Φ B s) :
    tower_data_probabilistic_independence_bounds Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => index_zero_index_type_constructors_3 𝓜.dl a b 1 κ.side 0 (mapped_model_polynomial 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => index_zero_index_type_constructors_3 𝓜.dl a b 2 κ.side 0 (mapped_model_polynomial 𝓜 g * mapped_model_polynomial 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => index_zero_index_type_constructors_3 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => index_zero_index_type_constructors_3 𝓜.dl a b 1 κ.side (-κ.e i) (mapped_model_polynomial 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => index_zero_index_type_constructors_3 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mapped_model_polynomial 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def def_beta_polynomial (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (l D a b : ℕ) (κ : combinatorial_data_structure Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  index_zero_index_type_constructors_3 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mapped_model_polynomial 𝓜 (𝓜.lattice_elem_from_scalars κ.frame) ^ l * mapped_model_polynomial 𝓜 κ.top ^ D)

def def_total_weight {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def def_structured_instance (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) (l D : ℕ) :
    auxiliary_decomposition_data_height_bound_specialization γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ where
  D := index_one_index_type_constructors_3 𝓜.dl (l + D + 2) (def_total_weight κ)
  W := 𝓜.W.map extend_polynomial
  z f := case_defined_polynomial_family 𝓜 (l + D + 2) (def_total_weight κ) (κ f)
  β f := def_beta_polynomial 𝓜 l D (l + D + 2) (def_total_weight κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem thm_exponent_bound {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ def_total_weight κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ def_total_weight κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem thm_norm_bound {φ : Type} [Fintype φ] (κ : φ → combinatorial_data_structure Φ B s) (f : φ) : (κ f).N ≤ def_total_weight κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem thm_eval_map_inl (q : MvPolynomial (γ ⊕ Fin s) ℤ) : ring_hom_from_pq c x (extend_polynomial q) = ring_hom_from_pq c (x ∘ Sum.inl) q := by
  simp [ring_hom_from_pq, extend_polynomial, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem thm_eval_bool_var (j : Bool) : ring_hom_from_pq c x (bool_variable_polynomial j) = x (.inr j) := by
  simp [ring_hom_from_pq, bool_variable_polynomial]

theorem thm_eval_beta_polynomial_construction_2 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    ring_hom_from_pq c x (index_one_index_type_constructors_3 dl a b) = ring_hom_from_pq c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [index_one_index_type_constructors_3, thm_eval_map_inl, thm_eval_bool_var]

theorem thm_eval_mul (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    poly_eval_via_split_hom c x Θ (P * P') = poly_eval_via_split_hom c x Θ P * poly_eval_via_split_hom c x Θ P' := by
  simp [poly_eval_via_split_hom]

theorem thm_eval_pow (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    poly_eval_via_split_hom c x Θ (P ^ n) = poly_eval_via_split_hom c x Θ P ^ n := by
  rw [poly_eval_via_split_hom, poly_eval_via_split_hom, Polynomial.eval₂_pow]

theorem thm_eval_map_compat (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom c x Θ (P.map extend_polynomial) = poly_eval_via_split_hom c (x ∘ Sum.inl) Θ P := by
  rw [poly_eval_via_split_hom, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (thm_eval_map_inl c x)

variable {c x Θ}

theorem thm_eval_beta_polynomial_construction_3 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : poly_eval_via_split_hom c x Θ P = ring_hom_from_pq c (x ∘ Sum.inl) dl ^ k * w) :
    poly_eval_via_split_hom c x Θ (index_zero_index_type_constructors_3 dl a b k j z P) = ring_hom_from_pq c x (index_one_index_type_constructors_3 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [index_zero_index_type_constructors_3, thm_eval_mul, hP, poly_eval_via_split_hom, Polynomial.eval₂_C, thm_eval_beta_polynomial_construction_2]
  simp only [map_mul, map_pow, thm_eval_map_inl, thm_eval_bool_var, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) {v : Φ → S}
  (boolean_component_weight : ∀ f, ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c (x ∘ Sum.inl) Θ (𝓜.el f))
include boolean_component_weight

theorem thm_eval_beta_polynomial_construction_4 (g : Φ) : poly_eval_via_split_hom c x Θ (mapped_model_polynomial 𝓜 g) = ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mapped_model_polynomial, thm_eval_map_compat, boolean_component_weight]

theorem thm_eval_beta_polynomial_construction_5 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : combinatorial_data_structure Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : tower_data_probabilistic_independence_bounds Φ s) :
    poly_eval_via_split_hom c x Θ (case_defined_polynomial_family 𝓜 a b κ i) = ring_hom_from_pq c x (index_one_index_type_constructors_3 𝓜.dl a b) * κ.sub_fin_succ 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight, pow_one])).trans ?_
    simp [combinatorial_data_structure.sub_fin_succ]
  · refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [thm_eval_mul, thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight, thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight]; ring)).trans ?_
    simp [combinatorial_data_structure.sub_fin_succ]
  · refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [poly_eval_via_split_hom])).trans ?_
    simp [combinatorial_data_structure.sub_fin_succ]
  · have := hb i
    refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight, pow_one])).trans ?_
    rfl

theorem thm_eval_beta (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : combinatorial_data_structure Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    poly_eval_via_split_hom c x Θ (def_beta_polynomial 𝓜 l D a b κ) = ring_hom_from_pq c x (index_one_index_type_constructors_3 𝓜.dl a b) * κ.power_param 𝓜 l D v u := by
  refine (thm_eval_beta_polynomial_construction_3 u hx 𝓜.dl κ.side _ (v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [thm_eval_mul, thm_eval_pow, thm_eval_pow, thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight, thm_eval_beta_polynomial_construction_4 𝓜 boolean_component_weight]; ring)).trans ?_
  simp [combinatorial_data_structure.power_param, zpow_neg, inv_pow]

end Eval
end beta_polynomial_construction

open beta_polynomial_construction in
theorem existence_of_unified_family_height_bound_assembly_3 : mv_polynomial_constructions := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨def_structured_instance 𝓜 κ l D, ?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) = 0
      rw [thm_eval_beta_polynomial_construction_2, h, zero_pow (by omega), zero_mul])
    have hW' : poly_eval_via_split_hom c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← thm_eval_map_compat]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * poly_eval_via_split_hom c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show poly_eval_via_split_hom c x Θ (Polynomial.derivative (𝓜.W.map extend_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, thm_eval_map_compat]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW morphism_evaluation_at_points hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have h_dual_deriv_2 : IsUnit (ring_hom_from_pq c' x (def_structured_instance 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_is_unit_4 := h_dual_deriv_2
    change IsUnit (ring_hom_from_pq c' x (index_one_index_type_constructors_3 _ _ _)) at h_is_unit_4
    rw [thm_eval_beta_polynomial_construction_2, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at h_is_unit_4
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_is_unit_4
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have boolean_component_weight : ∀ f, ring_hom_from_pq c' (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : poly_eval_via_split_hom c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← thm_eval_map_compat]; exact hW
    have hZ' : Z = (κ f).sub_fin_succ 𝓜 v u := funext fun i => h_dual_deriv_2.mul_left_cancel ((morphism_evaluation_at_points i).trans
      (thm_eval_beta_polynomial_construction_5 𝓜 boolean_component_weight u hx (κ f) (by omega) (thm_exponent_bound κ f) i))
    have hβ' : β = (κ f).power_param 𝓜 l D v u := h_dual_deriv_2.mul_left_cancel (hβ.trans
      (thm_eval_beta 𝓜 boolean_component_weight u hx (κ f) (by omega) (thm_norm_bound κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' boolean_component_weight
  · intro F _ c t ϑ v u hdl hW boolean_component_weight x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, ring_hom_from_pq c (x ∘ Sum.inl) 𝓜.dl * v f = poly_eval_via_split_hom c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact boolean_component_weight
    have hD : ring_hom_from_pq c x (def_structured_instance 𝓜 κ l D).D ≠ 0 := by
      show ring_hom_from_pq c x (index_one_index_type_constructors_3 _ _ _) ≠ 0
      rw [thm_eval_beta_polynomial_construction_2, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show poly_eval_via_split_hom c x ϑ (𝓜.W.map extend_polynomial) = 0
      rw [thm_eval_map_compat]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta_polynomial_construction_5 𝓜 hv' u hx (κ f) (by omega) (thm_exponent_bound κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact thm_eval_beta 𝓜 hv' u hx (κ f) (by omega) (thm_norm_bound κ f)

end bounded_height_framework.V.height_bound_assembly
