import Proofs.frame_data_evaluation

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {γ Φ B : Type} {s : ℕ}

namespace mv_polynomial_constructions

def extend_polynomial : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def mv_polynomial_bool_variable (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def denominator_base_polynomial (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  extend_polynomial dl ^ a * (mv_polynomial_bool_variable false * mv_polynomial_bool_variable true) ^ (b + 1)

def scaled_polynomial_by_bool_vars (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (extend_polynomial dl ^ (a - k) * mv_polynomial_bool_variable (!j) ^ (b + 1) * mv_polynomial_bool_variable j ^ ((b : ℤ) + 1 + z).toNat) * P

def mapped_element_polynomial (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map extend_polynomial

def case_polynomial_construction (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (a b : ℕ) (κ : frame_data_structure_height_bound_existence Φ B s) :
    tower_data_probabilistic_independence_bounds Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => scaled_polynomial_by_bool_vars 𝓜.dl a b 1 κ.side 0 (mapped_element_polynomial 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => scaled_polynomial_by_bool_vars 𝓜.dl a b 2 κ.side 0 (mapped_element_polynomial 𝓜 g * mapped_element_polynomial 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => scaled_polynomial_by_bool_vars 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => scaled_polynomial_by_bool_vars 𝓜.dl a b 1 κ.side (-κ.e i) (mapped_element_polynomial 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    scaled_polynomial_by_bool_vars 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mapped_element_polynomial 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def weighted_polynomial_construction (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (l D a b : ℕ) (κ : frame_data_structure_height_bound_existence Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  scaled_polynomial_by_bool_vars 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mapped_element_polynomial 𝓜 (𝓜.lattice_elem_from_scalars κ.frame) ^ l * mapped_element_polynomial 𝓜 κ.top ^ D)

def total_complexity_sum {φ : Type} [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def submodule_order_embedding (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s)
    (l D : ℕ) : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ where
  D := denominator_base_polynomial 𝓜.dl (l + D + 2) (total_complexity_sum κ)
  W := 𝓜.W.map extend_polynomial
  z f := case_polynomial_construction 𝓜 (l + D + 2) (total_complexity_sum κ) (κ f)
  β f := weighted_polynomial_construction 𝓜 l D (l + D + 2) (total_complexity_sum κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem component_bound_by_total {φ : Type} [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ total_complexity_sum κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem e_component_bound {φ : Type} [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ total_complexity_sum κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (component_bound_by_total κ f)

theorem n_component_bound {φ : Type} [Fintype φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) (f : φ) :
    (κ f).N ≤ total_complexity_sum κ :=
  (Nat.le_add_left _ _).trans (component_bound_by_total κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem evaluation_composition_inl (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (extend_polynomial q) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) q := by
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, extend_polynomial, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem evaluation_bool_variable (j : Bool) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (mv_polynomial_bool_variable j) = x (.inr j) := by
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, mv_polynomial_bool_variable]

theorem evaluation_denominator_base (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial dl a b) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [denominator_base_polynomial, evaluation_composition_inl, evaluation_bool_variable]

private theorem evaluation_multiplicative_mv_polynomial_constructions (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    polynomial_eval_via_hom c x Θ (P * P') = polynomial_eval_via_hom c x Θ P * polynomial_eval_via_hom c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem evaluation_power_mv_polynomial_constructions (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    polynomial_eval_via_hom c x Θ (P ^ n) = polynomial_eval_via_hom c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem evaluation_mapped_polynomial (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    polynomial_eval_via_hom c x Θ (P.map extend_polynomial) = polynomial_eval_via_hom c (x ∘ Sum.inl) Θ P := by
  rw [polynomial_eval_via_hom, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (evaluation_composition_inl c x))

variable {c x Θ}

private theorem eval_shifted_poly_identity (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : polynomial_eval_via_hom c x Θ P = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) dl ^ k * w) :
    polynomial_eval_via_hom c x Θ (scaled_polynomial_by_bool_vars dl a b k j z P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [scaled_polynomial_by_bool_vars, evaluation_multiplicative_mv_polynomial_constructions, hP, polynomial_eval_via_hom, Polynomial.eval₂_C, evaluation_denominator_base]
  simp only [map_mul, map_pow, evaluation_composition_inl, evaluation_bool_variable, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) {v : Φ → S}
  (boolean_component_weight : ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) 𝓜.dl * v f =
    polynomial_eval_via_hom c (x ∘ Sum.inl) Θ (𝓜.el f))
include boolean_component_weight

private theorem eval_elementary_poly_identity (g : Φ) :
    polynomial_eval_via_hom c x Θ (mapped_element_polynomial 𝓜 g) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mapped_element_polynomial, evaluation_mapped_polynomial, boolean_component_weight]

theorem eval_indexed_construction_identity (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : frame_data_structure_height_bound_existence Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : tower_data_probabilistic_independence_bounds Φ s) :
    polynomial_eval_via_hom c x Θ (case_polynomial_construction 𝓜 a b κ i) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial 𝓜.dl a b) * κ.sub_fin_succ 𝓜 v u i := by
  have hl := eval_elementary_poly_identity 𝓜 boolean_component_weight
  rcases i with (_ | g) | (_ | i) | i
  · exact (eval_shifted_poly_identity u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [frame_data_structure_height_bound_existence.sub_fin_succ])
  · exact (eval_shifted_poly_identity u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [evaluation_multiplicative_mv_polynomial_constructions, hl, hl]; ring)).trans
      (by simp [frame_data_structure_height_bound_existence.sub_fin_succ])
  · exact (eval_shifted_poly_identity u hx _ _ _ 1 (by omega) (by omega)
      (by simp [polynomial_eval_via_hom])).trans (by simp [frame_data_structure_height_bound_existence.sub_fin_succ])
  · exact eval_shifted_poly_identity u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact eval_shifted_poly_identity u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem eval_shifted_construction_identity (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : frame_data_structure_height_bound_existence Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    polynomial_eval_via_hom c x Θ (weighted_polynomial_construction 𝓜 l D a b κ) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial 𝓜.dl a b) * κ.power_param 𝓜 l D v u := by
  refine (eval_shifted_poly_identity u hx _ _ _ (v (𝓜.lattice_elem_from_scalars κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [frame_data_structure_height_bound_existence.power_param, zpow_neg, inv_pow])
  rw [evaluation_multiplicative_mv_polynomial_constructions, evaluation_power_mv_polynomial_constructions, evaluation_power_mv_polynomial_constructions,
    eval_elementary_poly_identity 𝓜 boolean_component_weight, eval_elementary_poly_identity 𝓜 boolean_component_weight]
  ring

end Eval

end mv_polynomial_constructions

open mv_polynomial_constructions in
theorem existence_of_approximation_family (γ Φ B : Type) (s : ℕ) (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → frame_data_structure_height_bound_existence Φ B s) (l D : ℕ) :
    ∃ 𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (Fin s ⊕ Bool) (tower_data_probabilistic_independence_bounds Φ s) φ,
      (∀ I, root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → 𝒜.separable_root_condition_separable_witt_p_adic_height I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ) Q R,
        (κ f).monic_homogeneous_degree_condition 𝓜 l D p n c Q R → 𝒜.witte_vector_evaluation_identity p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl ≠ 0 → polynomial_eval_via_hom c t ϑ 𝓜.W = 0 →
        (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝓜.dl * v f = polynomial_eval_via_hom c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D ≠ 0 ∧ polynomial_eval_via_hom c x ϑ 𝒜.W = 0 ∧
          (∀ f i, polynomial_eval_via_hom c x ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D =
            (κ f).sub_fin_succ 𝓜 v u i) ∧
          ∀ f, polynomial_eval_via_hom c x ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x 𝒜.D =
            (κ f).power_param 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨submodule_order_embedding 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial _ _ _) = 0
      rw [evaluation_denominator_base, h, zero_pow (by omega), zero_mul]
    have hW' : polynomial_eval_via_hom c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← evaluation_mapped_polynomial]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        polynomial_eval_via_hom c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change polynomial_eval_via_hom c x Θ (Polynomial.derivative (𝓜.W.map extend_polynomial)) ≠ 0
    rw [Polynomial.derivative_map, evaluation_mapped_polynomial]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW morphism_evaluation_at_points hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have h_dual_deriv : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (submodule_order_embedding 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_is_unit_3 : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (denominator_base_polynomial _ _ _)) := h_dual_deriv
    rw [evaluation_denominator_base, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_is_unit_3
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_is_unit_3
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * polynomial_eval_via_hom c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have boolean_component_weight : ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' (x ∘ Sum.inl) 𝓜.dl * v f =
        polynomial_eval_via_hom c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).sub_fin_succ 𝓜 v u := funext fun i => h_dual_deriv.mul_left_cancel <| (morphism_evaluation_at_points i).trans <|
      eval_indexed_construction_identity 𝓜 boolean_component_weight u hx (κ f) (by omega) (e_component_bound κ f) i
    have hβ' : β = (κ f).power_param 𝓜 l D v u := h_dual_deriv.mul_left_cancel <| hβ.trans <|
      eval_shifted_construction_identity 𝓜 boolean_component_weight u hx (κ f) (by omega) (n_component_bound κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← evaluation_mapped_polynomial]) boolean_component_weight
  · intro F _ c t ϑ v u hdl hW boolean_component_weight x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.inl) 𝓜.dl * v f =
        polynomial_eval_via_hom c (x ∘ Sum.inl) ϑ (𝓜.el f) := boolean_component_weight
    have hD : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (submodule_order_embedding 𝓜 κ l D).D ≠ 0 := by
      change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (denominator_base_polynomial _ _ _) ≠ 0
      rw [evaluation_denominator_base, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change polynomial_eval_via_hom c x ϑ (𝓜.W.map extend_polynomial) = 0
      rw [evaluation_mapped_polynomial]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact eval_indexed_construction_identity 𝓜 hv' u hx (κ f) (by omega) (e_component_bound κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact eval_shifted_construction_identity 𝓜 hv' u hx (κ f) (by omega) (n_component_bound κ f)

end multivariate_polynomial_homogeneous.approximation_teichmuller

end
