import Proofs.witt_vector_monomial_evaluation_2
import Proofs.witt_truncation_ring_hom

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial witt_vector_height_assembly.graded_valuation_witt_vectors
  witt_vector_height_assembly.graded_valuation_witt_vectors.witt_vector_truncation witt_vector_height_assembly.graded_valuation_witt_vectors.weight_filtration
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace witt_vector_monomial_evaluation

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)

theorem ring_hom_commutes_with_witt_vector_monomial_evaluation {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    monomial_evaluation_witt_vector_approximation_2 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (monomial_evaluation_witt_vector_approximation_2 v u μ) := by
  simp only [monomial_evaluation_witt_vector_approximation_2, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem product_rule_witt_vector_monomial_evaluation {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    monomial_evaluation_witt_vector_approximation_2 (v * w) u μ = monomial_evaluation_witt_vector_approximation_2 v u μ * monomial_evaluation_witt_vector_approximation_2 w 1 μ := by
  simp only [monomial_evaluation_witt_vector_approximation_2, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem ring_hom_commutes_with_C {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f) := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, ring_hom_commutes_with_witt_vector_monomial_evaluation, map_mul, map_pow]

theorem c_mul_product_rule {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b D (v * w) u f = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f * 𝒞.eval_powered_monomial_monomial_evaluation_computations b D w 1 f := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, product_rule_witt_vector_monomial_evaluation, Pi.mul_apply]
  ring

theorem c_degree_add_rule {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.eval_powered_monomial_monomial_evaluation_computations b (D + D') v u f = 𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f * v f.2 ^ D' := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, pow_add]
  ring

theorem c_ring_hom_commute {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.extended_monomial_eval inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.extended_monomial_eval inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, ring_hom_commutes_with_witt_vector_monomial_evaluation]
  · simp [computation_structure.extended_monomial_eval]
  · simp [computation_structure.extended_monomial_eval]

theorem c_inv_mul_product_rule {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.extended_monomial_eval inv (v * w) u f i = 𝒞.extended_monomial_eval inv v u f i * 𝒞.extended_monomial_eval inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, product_rule_witt_vector_monomial_evaluation]
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem c_inv_preserves_truncation {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (𝒞.extended_monomial_eval inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [computation_structure.extended_monomial_eval, Sum.elim_inl, computation_structure.indicator_map]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [monomial_evaluation_witt_vector_approximation_2] using hw μ.1
  · simpa [computation_structure.extended_monomial_eval] using hw (inv f.2)
  · simpa [computation_structure.extended_monomial_eval] using (hw g).mul (hw (inv f.2))

theorem c_preserves_truncation {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 m (𝒞.eval_powered_monomial_monomial_evaluation_computations b D w 1 f) := by
  simp only [computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param, monomial_evaluation_witt_vector_approximation_2, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).approx_eq_gamma (by ring)
end Classes

abbrev mv_poly_two_level (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Fin s => n

abbrev mv_poly_three_level (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def lift_to_three_level (ι : Type) (ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)) :
    witt_vector_family p Φ (mv_poly_three_level p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def constant_lift_to_three_level (ι : Type) : witt_vector_family p ι (mv_poly_three_level p Φ ι s n) :=
  witt_vector_family.map C (teichm_ller_lift p (fun _ : ι => n) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n))

theorem lift_truncation_bound (hn : 0 < n) {N : ℝ} {ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * field_extension_degree p 1 J)) (f : Φ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (lift_to_three_level ι ρ f) :=
  valuation_weight_filtration.coeff_in_filter_scaled.one_2.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact graded_valuation_witt_vectors.weight_filtration.mapped_polynomial_in_filtered_class (hρ f j (by omega))

theorem constant_truncation_bound (hn : 0 < n) (N : ℝ) (i : ι) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (constant_lift_to_three_level p Φ s n ι i) :=
  fun j hj => by
    rw [constant_lift_to_three_level, witt_vector_family.map, WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (by omega : j < n),
        one_mul]
    exact graded_valuation_witt_vectors.weight_filtration.constant_variable_in_filtered_class _

theorem evaluation_filter_bound (hn : 0 < n) (N : ℝ)
    {z : witt_vector_family p ι (mv_poly_three_level p Φ ι s n)}
    (hz : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled (graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z R ∈
      (graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ graded_valuation_witt_vectors.weight_filtration.filtration_monotone_witt_vector_weighted_filtration
      graded_valuation_witt_vectors.weight_filtration.algebra_map_in_filtration_zero_weight_filtration (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (graded_valuation_witt_vectors.weight_filtration.valuation_le_iff_scaled_le p hn a k).1 (mem_closed_sublevel_iff.1 hR a ha)
    change graded_valuation_witt_vectors.weight_filtration.weight_of_element p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def aeval_two_to_one : (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _) X

theorem aeval_monomial_formula_witt_vector_monomial_evaluation (a : grid_index_type fun _ : Φ => n) (r : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) :
    aeval_two_to_one p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem aeval_coefficient_bound_witt_vector_monomial_evaluation (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < graded_valuation_witt_vectors.weight_filtration.weight_of_element p a → H.coeff a = 0)) :
    aeval_two_to_one p Φ n H ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : field_extension_degree p 1 a ≤ k := by
    rw [graded_valuation_witt_vectors.weight_filtration.valuation_le_iff_scaled_le p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    rw [mem_closed_sublevel_iff]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [aeval_monomial_formula_witt_vector_monomial_evaluation]
  exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hH a).1 h1

variable (p s n) in
def witt_coefficient_extraction_witt_vector_monomial_evaluation (ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)) (J : grid_index_type fun _ : Fin s => n)
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n :=
  aeval_two_to_one p Φ n ((ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_lift_to_three_level p Φ s n Φ * lift_to_three_level Φ ρ) P).coeff J)

theorem coefficient_degree_norm_bound (hn : 0 < n) {N : ℕ} {ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * field_extension_degree p 1 J)) {t : ℕ}
    (J : grid_index_type fun _ : Fin s => n) (left_kernel_of_one_minus_eps : field_extension_degree p 1 J ≤ t) {k : ℕ} {P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n}
    (hP : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) : witt_coefficient_extraction_witt_vector_monomial_evaluation p s n ρ J P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := evaluation_filter_bound hn (N : ℝ)
    (fun f => ((constant_truncation_bound (s := s) hn (N : ℝ) f).mul (lift_truncation_bound (ι := Φ) hn hρ f)).approx_eq_gamma
        (by ring)) hP
  refine aeval_coefficient_bound_witt_vector_monomial_evaluation hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N))

variable (p s n) in
def witt_composed_evaluation {η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)) (f : ψ × Φ)
    (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) :
    mv_poly_three_level p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.eval_powered_monomial_monomial_evaluation_computations b E (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_lift_to_three_level p Φ s n (ζ ⊕ Option Φ) * 𝒞.extended_monomial_eval inv
        (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f) R

theorem witt_composed_evaluation_bound (hn : 0 < n) {N : ℝ} {ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (N * field_extension_degree p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    witt_composed_evaluation p s n 𝒞 inv b E ρ f R ∈
      (graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := graded_valuation_witt_vectors.weight_filtration.filtration_is_ring_filter (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, valuation_weight_filtration.coeff_in_filter_scaled Ψ 0 (n - 1) (lift_to_three_level (ζ ⊕ Option Φ) ρ g) := lift_truncation_bound hn hρ
  have scaled_eval_bound_2 : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    graded_valuation_witt_vectors.weight_filtration.pow_mem_f_zero Ψ
        (by simpa using c_preserves_truncation 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have homogeneous_form_eval_diophantine_approximation_main_2 := evaluation_filter_bound hn N (z := constant_lift_to_three_level p Φ s n (ζ ⊕ Option Φ) *
    𝒞.extended_monomial_eval inv (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((constant_truncation_bound hn N i).mul (c_inv_preserves_truncation 𝒞 inv hw f i)).approx_eq_gamma (by ring)) hR
  unfold witt_composed_evaluation
  simpa only [zero_add] using Ψ.mul scaled_eval_bound_2 homogeneous_form_eval_diophantine_approximation_main_2
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

variable (n) in
def witt_alg_hom_lift (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S) :
    (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S :=
  aevalTower (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def witt_quotient_alg_hom (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S) :
    (mv_poly_three_level p Φ ι s n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t :=
  (Ideal.Quotient.mkₐ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _).comp (mapAlgHom (witt_alg_hom_lift n v y))

theorem witt_quotient_hom_map_eq (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S)
    (P : mv_poly_three_level p Φ ι s n) :
    witt_quotient_alg_hom s t v y P = Ideal.Quotient.mk (graded_valuation_witt_vectors.witt_vector_truncation.truncation_ideal_witt_vector_truncation_3 p S s n t)
      (MvPolynomial.map (witt_alg_hom_lift n v y : (computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem witt_quotient_hom_constant_eq (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S) (P : mv_poly_two_level p Φ s n) :
    witt_quotient_alg_hom s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
          fun f => WittVector.map (algebraMap S (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t))
          (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) =>
            (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t x.1.1).coeff x.1.2) P := by
  have h : (witt_quotient_alg_hom (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
          fun f => WittVector.map (algebraMap S (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t))
          (v f)).toRingHom
        (fun x : tree_node_tree_pullback_submodule (fun _ : Fin s => n) =>
            (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_quotient_alg_hom, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, witt_alg_hom_lift,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, graded_valuation_witt_vectors.witt_vector_truncation.quotient_mk_C_eq_algebra_map_witt_vector_truncation_2]
      exact (ev_map_commute (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [witt_quotient_alg_hom, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector, witt_vector_family.map, WittVector.map_coeff, variable_filtration_witt_coefficient.coeff_of_witt_poly]
  exact DFunLike.congr_fun h P

theorem witt_map_frobenius_relation (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S)
    (ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)) (f : Φ) :
    WittVector.map (witt_quotient_alg_hom s t v y).toRingHom (lift_to_three_level ι ρ f) =
      graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map ρ
          (fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g))
              (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) f := by
  rw [lift_to_three_level, map_add, map_one, graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_quotient_hom_constant_eq v y _

theorem witt_truncate_map_var (v : witt_vector_family p Φ S) (y : witt_vector_family p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (witt_quotient_alg_hom s t v y).toRingHom
      (constant_lift_to_three_level p Φ s n ι i)) = WittVector.truncate n (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (y
          i)) := by
  refine variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff, constant_lift_to_three_level, witt_vector_family.map,
    WittVector.map_coeff, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, witt_quotient_alg_hom, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, witt_alg_hom_lift, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        graded_valuation_witt_vectors.witt_vector_truncation.quotient_mk_C_eq_algebra_map_witt_vector_truncation_2]
  rfl

theorem witt_evaluation_compatibility {ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)} (v : witt_vector_family p Φ S)
    {v' : witt_vector_family p Φ (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)}
    (hv' : ∀ g, number_field_height_closure.witt_vector_prefix_eq n (v' g) (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
      graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map ρ
          (fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g))
              (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) g))
    (P : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v' P = witt_quotient_alg_hom s t v v
        (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_lift_to_three_level p Φ s n Φ * lift_to_three_level Φ ρ) P) := by
  rw [ev_map_commute]
  refine DFunLike.congr_fun (ev_witt_truncation_invariant fun g => ?_) P
  rw [variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv' g)]
  simp only [witt_vector_family.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [witt_truncate_map_var, witt_map_frobenius_relation]

theorem witt_hom_self_eval_eq (v : witt_vector_family p Φ S)
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : Φ => n) :
    witt_alg_hom_lift n v v H = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (aeval_two_to_one p Φ n H) := by
  have h : witt_alg_hom_lift n v v = (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v).comp (aeval_two_to_one p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, witt_alg_hom_lift, aeval_two_to_one, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, witt_alg_hom_lift, aeval_two_to_one, aevalTower_X, ev_witt_X_is_coeff]
  exact DFunLike.congr_fun h H

theorem witt_main_composition_identity (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : witt_vector_family p Φ (mv_poly_two_level p Φ s n)} (v : witt_vector_family p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : witt_vector_family p Φ (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)}
    (hv' : ∀ g, number_field_height_closure.witt_vector_prefix_eq n (v' g) (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
      graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map ρ
          (fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g))
              (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) g))
    (f : ψ × Φ) (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) :
    scaled_left_sum (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v'
        (fun j => Units.map (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t :
          WittVector p S →* WittVector p (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) (u j)) f) R
        (𝒞.extended_monomial_eval inv v'
          (fun j => Units.map (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t :
            WittVector p S →* WittVector p (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) (u j)) f) =
      algebraMap S (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t) ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        witt_quotient_alg_hom s t v (𝒞.extended_monomial_eval inv v u f) (witt_composed_evaluation p s n 𝒞 inv b E ρ f R) := by
  set Ψ := witt_quotient_alg_hom s t v (𝒞.extended_monomial_eval inv v u f) with hΨ
  set w := graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map ρ
      (fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g))
          (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) with h_w_def_2
  set u' := fun j =>
    Units.map (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t : WittVector p S →* WittVector p
        (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (lift_to_three_level (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_map_frobenius_relation v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (mv_poly_three_level p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0) *
        Ψ ((𝒞.eval_powered_monomial_monomial_evaluation_computations b E (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.eval_powered_monomial_monomial_evaluation_computations b E v' u' f).coeff 0 =
        (𝒞.eval_powered_monomial_monomial_evaluation_computations b E
            ((fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← ring_hom_commutes_with_C, ← ring_hom_commutes_with_C]
      refine congrArg (fun x => 𝒞.eval_powered_monomial_monomial_evaluation_computations b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, c_mul_product_rule, WittVector.mul_coeff_zero, hu', ring_hom_commutes_with_C, graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt,
        WittVector.map_coeff,
      ← hw, ← h1, ring_hom_commutes_with_C, WittVector.map_coeff]
    rfl
  have he : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v' u' f) R =
      Ψ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (constant_lift_to_three_level p Φ s n (ζ ⊕ Option Φ) * 𝒞.extended_monomial_eval inv
          (lift_to_three_level (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [ev_map_commute]
    refine DFunLike.congr_fun (ev_witt_truncation_invariant fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.extended_monomial_eval inv v' u' f i) =
        WittVector.truncate n (𝒞.extended_monomial_eval inv
            ((fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g)) * w) u' f i) := by
      rw [← c_ring_hom_commute, ← c_ring_hom_commute]
      refine congrArg (fun x => 𝒞.extended_monomial_eval inv x _ f i) (funext fun g => ?_)
      exact variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 (hv' g)
    rw [e1, c_inv_mul_product_rule, map_mul, hu', c_ring_hom_commute]
    simp only [witt_vector_family.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_truncate_map_var]
    congr 1
    all_goals first | rfl | rw [c_ring_hom_commute] | rw [← hw, ← h1, c_ring_hom_commute]
  rw [scaled_left_sum, hg, he, witt_composed_evaluation, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def witt_inclusion_alg_hom (ζ : Type) : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Option Φ => n) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ fun o => teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr o)

theorem witt_inclusion_eval_eq {ζ S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (z : witt_vector_family p (ζ ⊕ Option Φ) S)
    (X : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Option Φ => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z (witt_inclusion_alg_hom p n ζ X) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z).comp (witt_inclusion_alg_hom p n ζ) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, witt_inclusion_alg_hom, ev_witt_X_is_coeff]
    rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, ev_witt_X_is_coeff]
    rfl
  exact DFunLike.congr_fun h X

theorem witt_inclusion_preserves_bound {ζ : Type} (hn : 0 < n) {X : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) : witt_inclusion_alg_hom p n ζ X ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c := by
  have h : aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_bounded_weight _ (valuation_weight_filtration.weight_filtration_monotone _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ a)
      (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff v.2]
      exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (graded_valuation_witt_vectors.weight_filtration.valuation_le_iff_scaled_le p hn a c).1 (mem_closed_sublevel_iff.1 hX a ha))
  have e : witt_inclusion_alg_hom p n ζ X = aeval (fun v : tree_node_tree_pullback_submodule (fun _ : Option Φ => n) =>
      (teichm_ller_lift p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_closed_sublevel_iff]
  intro b hb
  rw [graded_valuation_witt_vectors.weight_filtration.valuation_le_iff_scaled_le p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem witt_vector_polynomial_evaluation_identity [Finite Φ] (clear : hensel_lifting_filtration.norm_extension_property) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : computation_structure Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : computable_with_exp_bound (computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < graded_valuation_witt_vectors.weight_filtration.weight_of_element p a → H.coeff a = 0)) :
    ∃ R' : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (v : witt_vector_family p Φ S) (u : η → (WittVector p S)ˣ),
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          witt_alg_hom_lift n v (𝒞.extended_monomial_eval inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n) (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) =>
      clear p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Φ n c h hn hh
  choose sign_order_encard_bounds h_sign_order_bounds h_sign_order_bound using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * witt_inclusion_alg_hom p n ζ (sign_order_encard_bounds (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : field_extension_degree p 1 a ≤ k := by
      rw [graded_valuation_witt_vectors.weight_filtration.valuation_le_iff_scaled_le p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      rw [mem_closed_sublevel_iff]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := witt_inclusion_preserves_bound (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_closed_sublevel_iff.2 fun b hb => le_of_eq (mem_valuation_set_iff_val_eq.1 (h_sign_order_bounds (H.coeff a) (hH a).1) b hb))
    simpa using mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : grid_index_type fun _ : ζ ⊕ Option Φ => n) (r : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n),
        witt_alg_hom_lift n v (𝒞.extended_monomial_eval inv v u f) (monomial a r) =
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v r * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (𝒞.extended_monomial_eval inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => n) v).toRingHom
          (fun x : tree_node_tree_pullback_submodule (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.extended_monomial_eval inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.extended_monomial_eval inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, witt_inclusion_eval_eq, e, h_sign_order_bound _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end witt_vector_monomial_evaluation

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
