import Proofs.number_field_height_bounds_2

set_option autoImplicit false

noncomputable section
namespace good_triples_height.P
open matrix_quadratic_form_bounds theta_series_lie_algebra Matrix Complex MvPolynomial
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht scaling_factor_existence minimal_height_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def polynomial_annihilation_property_lie_module_parameters (g r M b : ℕ) : Prop := ∀ c₀ : coefficient_sum_type g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (coefficient_sum_type g r M)) ℤ),
  (∀ f ∈ 𝓔, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f b (2 ^ b) ∧ ∀ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T c₀ ≠ 0 →
    aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T)) f = 0) ∧
  ∀ x : coefficient_sum_type g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (coefficient_sum_type g r M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) x) f = 0) → bounded_prime_predicate (all_valid_partitions_finset g M) x →
    ∃ T ∈ extended_siegel_domain g r, theta_series_lie_algebra.co M T c₀ ≠ 0 ∧ F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T = x

theorem weighted_degree_preservation {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (i₀ : Fin D.n) {x y : coefficient_sum_type g r M → ℂ} (h : valid_params_probabilistic_independence_bounds x y) :
    valid_params_probabilistic_independence_bounds (monomial_two_var D.α x) (monomial_two_var D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [monomial_two_var, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem nonzero_equivalence {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem p_adic_lift_bound (eq : polynomial_annihilation_property_lie_module_parameters g r M R) {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : triplet_structure (g + r)}
    (hp : p ∈ extended_siegel_domain g r) (off : bounded_prime_predicate (all_valid_partitions_finset g M) (theta_series_lie_algebra.co M p)) {c : coefficient_sum_type g r M} (hc : theta_series_lie_algebra.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {int_seq_to_bounded_denom : σ} {fintype_index : coefficient_sum_type g r M → σ} {alg_independent_y : Fin D.n → σ} (hz : S int_seq_to_bounded_denom = height_bounds_and_theta_series_approximation.epsilon_M M) (hz' : ξ int_seq_to_bounded_denom = height_bounds_and_theta_series_approximation.epsilon_M M)
    (hx : S ∘ fintype_index = F.proportional_entries_from (theta_series_lie_algebra.co M) c p) (hy : S ∘ alg_independent_y = F.proportional_entries_from D.θ i₀ p) :
    ∃ T ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M T) (ξ ∘ fintype_index) ∧ D.θ T i₀ ≠ 0 ∧ F.proportional_entries_from D.θ i₀ T = ξ ∘ alg_independent_y := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M p) (S ∘ fintype_index) := hx ▸ theta_ratio_equality hc
  have nz : ∀ k, theta_series_lie_algebra.co M p k ≠ 0 → (ξ ∘ fintype_index) k ≠ 0 := fun k h => ne _ ((nonzero_equivalence p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (coefficient_sum_type g r M) => o.elim int_seq_to_bounded_denom fintype_index) = fun o => o.elim (t int_seq_to_bounded_denom) (t ∘ fintype_index) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := e2 (ξ ∘ fintype_index) (fun f hf => by
      have := rel _ (rename_preserves_coeff_bound (e1 f hf).1 fun o => o.elim int_seq_to_bounded_denom fintype_index) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : valid_params_probabilistic_independence_bounds (theta_series_lie_algebra.co M T) (ξ ∘ fintype_index) := sum_bounded_by_next_growth ▸ theta_ratio_equality t2
  have m0 : monomial_two_var D.α (ξ ∘ fintype_index) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show theta_series_lie_algebra.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (nonzero_equivalence (weighted_degree_preservation D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (alg_independent_y i) * rename fintype_index (monomial (D.α i₀) (1 : ℤ)) - rename fintype_index (monomial (D.α i) 1)) =
      (t ∘ alg_independent_y) i * monomial_two_var D.α (t ∘ fintype_index) i₀ - monomial_two_var D.α (t ∘ fintype_index) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, monomial_two_var, Function.comp_apply]
  have := rel _ (((((linear_recurrence_and_polynomial_bounds.integer_matrix_properties.X (alg_independent_y i)).mul (rename_preserves_coeff_bound (monomial_integral_element_bounds (D.α i₀)) fintype_index)).mono (by have := dg i₀; omega) le_rfl).sub_2
    ((rename_preserves_coeff_bound (monomial_integral_element_bounds (D.α i)) fintype_index).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((nonzero_equivalence (weighted_degree_preservation D i₀ p1) i₀).2 hi)]
    exact (congrFun (conj_implies_same_norm (weighted_degree_preservation D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (conj_implies_same_norm (weighted_degree_preservation D i₀ p2)) (i, i₀)).symm.trans this.symm

structure full_setup_structure (g r M R : ℕ) where
  (𝔲 theta_series_sub : Sub r)
  D : cell_lifting_data g r M 𝔲
  D₁ : cell_lifting_data g r M theta_series_sub
  (𝔮 𝔟 h_lie_subalgebra : Lie (g + r))
  (p q : triplet_structure (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ coefficient_sum_type g r M × coefficient_sum_type g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : coefficient_sum_type g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : composite_prop_bundle
  l : symplectic_orbit_axioms_bundle
  rk : vanishing_limit_property
  eq : polynomial_annihilation_property_lie_module_parameters g r M R
  off : ∀ T ∈ extended_siegel_domain g r, bounded_prime_predicate (all_valid_partitions_finset g M) (theta_series_lie_algebra.co M T)
  al : D.polynomial_data_structure ∧ D₁.polynomial_data_structure
  height_of_evaluation : ∀ T ∈ extended_siegel_domain g r, D.height_of_evaluation T = theta_series_lie_algebra.rank_in_subset F.algebraic_closure_Q_in_C (D.θ T) ∧ D₁.height_of_evaluation T = theta_series_lie_algebra.rank_in_subset F.algebraic_closure_Q_in_C (D₁.θ T)
  matrix_compatibility_under_map : ∀ T T', theta_series_lie_algebra.good_sequence_properties 𝔮 T → T' ∈ theta_series_lie_algebra.shifted_set 𝔟 T → theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra T' → algebraic_dependence_over_subfield_theta_series_lie_algebra F.algebraic_closure_Q_in_C (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : lie_algebra_extension_property 𝔮 𝔟 h_lie_subalgebra theta_series_sub
  hu : pair_well_formed g 𝔲 ≤ 𝔟
  hp : theta_series_lie_algebra.good_sequence_properties 𝔮 p
  hq : theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra q
  of_symm_c : q ∈ theta_series_lie_algebra.shifted_set 𝔟 p
  full : theta_series_lie_algebra.product_height 𝔟 p ≤ theta_series_lie_algebra.product_height (𝔟 ⊓ combined_lie_algebra 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : valuation_matrix_data b 𝒢
  valuation_matrix : valuation_matrix_data b 𝒬
  pair : ∀ p ∈ extended_siegel_domain g r, ∀ p' ∈ extended_siegel_domain g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : coefficient_sum_type g r M × coefficient_sum_type g r M =>
    theta_series_lie_algebra.co M p k.1 * theta_series_lie_algebra.co M p' k.2) F = 0) ↔ ∃ δ ∈ star_preserves_lie_bracket g r M, ∃ δ' ∈ star_preserves_lie_bracket g r M,
      theta_series_lie_algebra.good_sequence_properties 𝔮 (multiplicative_action_instance δ.1 p) ∧ theta_series_lie_algebra.good_sequence_properties h_lie_subalgebra (multiplicative_action_instance δ'.1 p') ∧ multiplicative_action_instance δ'.1 p' ∈ theta_series_lie_algebra.shifted_set 𝔟 (multiplicative_action_instance δ.1 p)
  alg : ∀ i, a i ∈ F.algebraic_closure_Q_in_C
  epsilon_M : a e₃ = height_bounds_and_theta_series_approximation.epsilon_M M
  mem : p ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 (a ∘ e₁)
  excluded_index : ¬ D.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : theta_series_lie_algebra.co M p c ≠ 0 ∧ theta_series_lie_algebra.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem span_le_of_mem (G : composite_prop_bundle) {𝔲 : Sub r} {D : cell_lifting_data g r M 𝔲} (al : D.polynomial_data_structure) {T τ : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (h : τ ∈ D.unit_avoidance_subset F.algebraic_closure_Q_in_C T) : D.good_dim (D.closure_transfer_across_spans τ) ≤ D.good_dim (D.closure_transfer_across_spans T) :=
  D.degree_monotone_in_subset G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.algebraic_closure_Q_in_C inferInstance T hT).1 h⟩)

namespace full_setup_structure
variable (s : full_setup_structure g r M R)
def x : coefficient_sum_type g r M → ℂ := F.proportional_entries_from (theta_series_lie_algebra.co M) s.c s.p
def x' : coefficient_sum_type g r M → ℂ := F.proportional_entries_from (theta_series_lie_algebra.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.proportional_entries_from s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.proportional_entries_from s.D₁.θ s.i' s.q

theorem index_type_constructor {T T' : triplet_structure (g + r)} (h : theta_series_lie_algebra.good_sequence_properties s.𝔮 T) (h' : theta_series_lie_algebra.good_sequence_properties s.h_lie_subalgebra T') (w : T' ∈ theta_series_lie_algebra.shifted_set s.𝔟 T)
    (v : T ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.unit_avoidance_subset F.algebraic_closure_Q_in_C T)
    (sd : s.D₁.good_dim (s.D₁.closure_transfer_across_spans T') ≤ s.D₁.good_dim (s.D₁.closure_transfer_across_spans s.q) + s.D₁.height_of_evaluation T') : s.D.height_of_evaluation T = 0 ∧ s.D₁.height_of_evaluation T' = 0 := by
  have r1 := valuation_inequality_under_relation s.rk (s.D.spectrum_ncard h.1) (s.D₁.spectrum_ncard h'.1) (s.matrix_compatibility_under_map T T' h w h')
  rw [← (s.height_of_evaluation T h.1).1, ← (s.height_of_evaluation T' h'.1).2] at r1
  suffices z : s.D.height_of_evaluation T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.excluded_index ⟨s.D.unit_avoidance_subset F.algebraic_closure_Q_in_C T, ((s.G.f.lie_adjoint_bilinear_forms _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.algebraic_closure_Q_in_C
    inferInstance T h.1).1, lo, trunc_sub_x ((good_set_preservation _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).root_map_closed_map
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (span_le_of_mem s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.good_dim (s.D.closure_transfer_across_spans s.p) + s.D.height_of_evaluation T
  obtain ⟨a1, a2, -⟩ := s.l.rank_exchange g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := s.l.rank_exchange g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.of_symm_c s.hq
  have c1 := s.hp.rank_formula_two_times_dim s.l h
  have c2 := s.hq.rank_formula_two_times_dim s.l h'
  have abs_le_one_cases := lie_ideal_monotone (inf_le_left : s.𝔟 ⊓ combined_lie_algebra s.𝔲 T ≤ s.𝔟) T
  have main_result_step_three := s.full
  have d1 := cell_lifting_data.degree_plus_finrank_identity_for_torus s.l s.al.1 h.1
  have d2 := cell_lifting_data.degree_plus_finrank_identity_for_torus s.l s.al.1 s.hp.1
  have d3 := cell_lifting_data.degree_plus_finrank_identity_for_torus s.l s.al.2 h'.1
  have D4_vec_mul_injective := cell_lifting_data.degree_plus_finrank_identity_for_torus s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : bounded_prime_ideal R S I)
    (ia : Fin s.m' → σ) (fintype_index inv_inr_inr_inr_inl : coefficient_sum_type g r M → σ) (alg_independent_y : Fin s.D.n → σ)
    (h_approx_bounded : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ fintype_index = s.x) (hx' : S ∘ inv_inr_inr_inr_inl = s.x') (hy : S ∘ alg_independent_y = s.y)
    (hy' : S ∘ h_approx_bounded = s.y') (ring_hom_agreement_on_vanishing_elements : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : triplet_structure (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.algebraic_closure_Q_in_C P → eval ξ P = 0 → P ∈ I) ∧
      theta_series_lie_algebra.good_sequence_properties s.𝔮 T ∧ theta_series_lie_algebra.good_sequence_properties s.h_lie_subalgebra T' ∧ T' ∈ theta_series_lie_algebra.shifted_set s.𝔟 T ∧ T ∈ approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.unit_avoidance_subset F.algebraic_closure_Q_in_C T ∧ (s.D.θ T s.i ≠ 0 ∧ F.proportional_entries_from s.D.θ s.i T = ξ ∘ alg_independent_y) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.proportional_entries_from s.D₁.θ s.i' T' = ξ ∘ h_approx_bounded := by
  obtain ⟨ξ, z, combined_gauge_map⟩ := s.G.f.nullstellensatz_field σ I F.algebraic_closure_Q_in_C hI.1 alg_closure_countable
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_eq_aeval_lie_module_parameters ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (combined_gauge_map _ (over_X _ i) ((eval_X i).trans k))))
  have idempotent_commutes_with_a : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements i)
  have integer_matrix_one : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.epsilon_M
  have total_scale : ξ (ia s.e₃) = _ := (congrFun idempotent_commutes_with_a s.e₃).trans s.epsilon_M
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := p_adic_lift_bound s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne integer_matrix_one total_scale hx hy
  obtain ⟨T', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := p_adic_lift_bound s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne integer_matrix_one total_scale hx' hy'
  have bound_iterated := s.hb
  have pp : ∀ {x y x' y' : coefficient_sum_type g r M → ℂ}, valid_params_probabilistic_independence_bounds x y → valid_params_probabilistic_independence_bounds x' y' →
      valid_params_probabilistic_independence_bounds (fun k : coefficient_sum_type g r M × coefficient_sum_type g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', h_obtained_2, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 h_obtained_2, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨embed_to_r_vector, k, hk⟩ := s.valuation_matrix P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : coefficient_sum_type g r M × coefficient_sum_type g r M =>
        (X (fintype_index k.1) * X (inv_inr_inr_inr_inl k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : coefficient_sum_type g r M × coefficient_sum_type g r M => (t ∘ fintype_index) k.1 * (t ∘ inv_inr_inr_inr_inl) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← vanishing_independent_of_kappa_vars _ hk (pp t2 double_submodule_via_product), ← idempotent_commutes_with_a, ← ev]
    refine rel _ (bound_monotone_in_R (b' := s.b) ((embed_to_r_vector.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) bound_iterated (by omega)) ?_
    · rintro (i | i)
      exacts [(linear_recurrence_and_polynomial_bounds.integer_matrix_properties.X _).mono one_le_two le_rfl, ((linear_recurrence_and_polynomial_bounds.integer_matrix_properties.X _).mul (linear_recurrence_and_polynomial_bounds.integer_matrix_properties.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', vanishing_independent_of_kappa_vars _ hk (pp (theta_ratio_equality s.ne.1) (theta_ratio_equality s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [gl_rep_one] using And.intro s.hp (And.intro s.hq s.of_symm_c)⟩ P hP
  have q_bracket_bound := s.D.theta_equivariance s.G s.l d1 t1
  have pm_identity := s.D₁.theta_equivariance s.G s.l d2 u1
  have ev_negation_identity : valid_params_probabilistic_independence_bounds (s.D.θ T) (ξ ∘ alg_independent_y) := opaque_implication_3 ▸ theta_ratio_equality sum_bounded_by_next_growth
  have four_arg_typed_product : valid_params_probabilistic_independence_bounds (s.D.θ s.p) (S ∘ alg_independent_y) := by rw [hy]; exact theta_ratio_equality s.ne.2.2.1
  refine ⟨ξ, _, _, z, combined_gauge_map, d3, D4_vec_mul_injective, complex_sum_bounded_by, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(nonzero_equivalence q_bracket_bound _).2 sum_bounded_by_next_growth,
    Eq.trans (funext fun i => congrFun (conj_implies_same_norm q_bracket_bound) (i, s.i)) opaque_implication_3⟩, (nonzero_equivalence pm_identity _).2 triple_product_of_t_minus_one_is_zero,
    Eq.trans (funext fun i => congrFun (conj_implies_same_norm pm_identity) (i, s.i')) u4⟩
  · obtain ⟨embed_to_r_vector, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) alg_independent_y) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ alg_independent_y)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [vanishing_independent_of_kappa_vars _ hk q_bracket_bound, ← vanishing_independent_of_kappa_vars _ hk ev_negation_identity, ← idempotent_commutes_with_a, ← ev]
    refine rel _ (bound_monotone_in_R (rename_preserves_coeff_bound embed_to_r_vector _) (by omega) (by omega)) ?_
    rw [ev, ha, vanishing_independent_of_kappa_vars _ hk four_arg_typed_product]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (combined_gauge_map _ (over_rename_preserves o alg_independent_y) (by rw [eval_rename, homogeneous_eval_vanishing_equiv_lie_module_parameters hk ev_negation_identity, ← homogeneous_eval_vanishing_equiv_lie_module_parameters hk q_bracket_bound]; exact h))
    rwa [eval_rename, homogeneous_eval_vanishing_equiv_lie_module_parameters hk four_arg_typed_product] at this

theorem linear_form_in_ideal {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : bounded_prime_ideal R S I)
    (combined_gauge_map : ∀ P, Over F.algebraic_closure_Q_in_C P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.algebraic_closure_Q_in_C) : X j - C (S j) ∈ I := by
  have m := combined_gauge_map _ (linear_poly_is_over_subfield j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem y_generator_in_ideal {I} (hI : bounded_prime_ideal R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (ring_hom_agreement_on_vanishing_elements : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, ⟨-, iterate_ack_four_le_ack_six⟩, a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => ring_hom_agreement_on_vanishing_elements (.inl i)
  have e : F.proportional_entries_from s.D₁.θ s.i' T' = s.y' := iterated_ackermann_bound_galois_descent_iterated_bounds.trans (funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements (.inr i)))
  have k := (s.index_type_constructor a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A (le_add_right (span_le_of_mem s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_eval_vanishing_equiv_lie_module_parameters hk (theta_ratio_equality a7)).1 (by rw [e]; exact (homogeneous_eval_vanishing_equiv_lie_module_parameters hk (theta_ratio_equality s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.height_of_evaluation T a1.1).1, valuation_zero_iff_ratios_in_subfield s.rk (s.D.spectrum_ncard a1.1)] at k
  exact linear_form_in_ideal hI combined_gauge_map (j := .inr (.inr j)) ((congrFun iterate_ack_four_le_ack_six j).subst (motive := (· ∈ F.algebraic_closure_Q_in_C)) (k s.i j))

theorem ideal_membership_inr_alt (def_delta_applied_term : ∀ j, s.y j ∈ F.algebraic_closure_Q_in_C) {I}
    (hI : bounded_prime_ideal R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (ring_hom_agreement_on_vanishing_elements : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, a2, a3, -, -, ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩, -, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => ring_hom_agreement_on_vanishing_elements (.inl i)
  have e : F.proportional_entries_from s.D.θ s.i T = s.y := iterate_ack_four_le_ack_six.trans (funext fun i => by simpa [sub_eq_zero] using z _ (ring_hom_agreement_on_vanishing_elements (.inr i)))
  have k := valuation_inequality_under_relation s.rk (s.D.spectrum_ncard a1.1) (s.D₁.spectrum_ncard a2.1) (s.matrix_compatibility_under_map T T' a1 a3 a2)
  rw [(valuation_zero_iff_ratios_in_subfield s.rk (s.D.spectrum_ncard a1.1)).2 fun c i => (congrFun (conj_implies_same_norm (theta_ratio_equality ackermann_bound_by_A)) (i, c)).subst
    (motive := (· ∈ F.algebraic_closure_Q_in_C)) (by rw [e]; exact div_mem (def_delta_applied_term i) (def_delta_applied_term c)), Nat.le_zero,
    valuation_zero_iff_ratios_in_subfield s.rk (s.D₁.spectrum_ncard a2.1)] at k
  exact linear_form_in_ideal hI combined_gauge_map (j := .inr (.inr j)) ((congrFun iterated_ackermann_bound_galois_descent_iterated_bounds j).subst (motive := (· ∈ F.algebraic_closure_Q_in_C)) (k s.i' j))

def lift_polynomial_set (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (linear_recurrence_and_polynomial_bounds.integer_matrix_properties P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (h_mu_property : ideal_extension_sum) (hR : growth_param_conditions R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((coefficient_sum_type g r M ⊕ coefficient_sum_type g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.level_relation (approximation_structure_probabilistic_independence_bounds (extended_siegel_domain g r) s.D₁.θ (s.lift_polynomial_set (E 3 R)) s.a) s.q := by
  rintro ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.clifford_identities _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W w_of_EE_identity ⟨_, w_of_WEx_identity, s.ne.2.2.2⟩
  have admissible_from_relation : ∀ P, P ∈ F.affine_substitution s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.proportional_entries_from s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, bounded_of_succ⟩ := h_mu_property _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.affine_substitution s.D₁.θ s.i' W).comap (e2_matrix_product s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_substitute_mu_vars _ _ P).symm.trans ((admissible_from_relation _).1 (Ideal.mem_comap.1 h) _ w_of_WEx_identity s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (admissible_from_relation _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := exists_weighted_homogeneous_approximant linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.p_ne_two_jet_integral_uniqueness a s.i'
        have cyclic_shift_option : Le 0 (E 2 R) (E 2 R) := Le.le_of_le_R le_rfl
        rw [eval_substitute_mu_vars, eval_map_eq_aeval_lie_module_parameters, ← two_pow_le_ack_three _ _ (div_self t2), vanishing_independent_of_kappa_vars _ p2 (theta_ratio_equality t2)]
        refine (W_cubed_zero t1).2 P ⟨⟨p1.mono (approximation_growth_bounds.approximate_function hR (cyclic_shift_option.add cyclic_shift_option).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (approximation_growth_bounds.approximate_function (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.mul (Le.pow (cyclic_shift_option.add Le.rational_num_bound) (Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 2 c1)))
            (Le.pow Le.rational_num_bound (Le.le_of_le_R le_rfl)))
        · rw [← vanishing_independent_of_kappa_vars _ p2 (theta_ratio_equality s.ne.2.2.2), two_pow_le_ack_three _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, combined_gauge_map, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, -, a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (bounded_of_succ (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, e2_matrix_product])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.affine_substitution s.D₁.θ s.i' W := fun Q => by
    have := bounded_of_succ (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, e2_matrix_product, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (homogeneous_eval_vanishing_equiv_lie_module_parameters hk (theta_ratio_equality a7)).1 (by
    rw [iterated_ackermann_bound_galois_descent_iterated_bounds, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have double_poly_map : s.D₁.good_dim W ≤ s.D₁.height_of_evaluation T' := s.D₁.degree_monotone_in_subset s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (combined_gauge_map _ (over_rename_preserves o _) (by
      rw [eval_rename, ← iterated_ackermann_bound_galois_descent_iterated_bounds]; exact (homogeneous_eval_vanishing_equiv_lie_module_parameters hk (theta_ratio_equality a7)).2 h))) k hk⟩
  have := (s.index_type_constructor a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ((h_val_eq_max T' m1).trans (Nat.add_le_add_left double_poly_map _))).2
  exact absurd (W_Ex_zero_if_EE_eigen.trans double_poly_map) (by omega)

end full_setup_structure
end good_triples_height.P
