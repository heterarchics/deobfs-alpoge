import Proofs.valuation_height_bounds_14
import Proofs.bounded_counting_heights
import Proofs.subexponential_growth_bound
set_option autoImplicit false

namespace homogeneous_limit_heights
open transcendence_bounded_freeness MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal Matrix
noncomputable section
theorem kigami_limit_function {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι dual_algebraic_closure_Q) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, weighted_sum_sieve_parameters_and_approximation (fun j => aeval z (a j)) ≤ d * weighted_sum_sieve_parameters_and_approximation z + C := by
  by_contra! q
  have σ : ultrafilter_limit_structure_reduction_valuation_roth := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := transcendence_bounded_freeness.asymptotic_height_bound.lift_finite_index_family z
  have e' := eventually_all.2 fun j => transcendence_bounded_freeness.asymptotic_height_bound.ultrapower_aeval_coefficientwise (MvPolynomial.map (algebraMap dual_algebraic_closure_Q σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.pred_comp_constant _) w
  obtain ⟨C, hC⟩ := σ.valuation_inequality_to_logarithmic_bound (fun j => aeval w (MvPolynomial.map (algebraMap dual_algebraic_closure_Q σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (e.and (e'.and (σ.rep_zero_eventually.and (σ.tendsto_coe_completion.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, height_const_zero] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (abs_log_height_nonneg _)) a_le_t_minus_invR_times_J_with_Q)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := transcendence_bounded_freeness.asymptotic_height_bound.valuation_span_power_bound_generic_point_valuation O ((h j).map (algebraMap dual_algebraic_closure_Q σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (e.and (e'.and (hC.and (σ.tendsto_coe_completion.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl a_le_t_minus_invR_times_J_with_Q))
theorem cost_structure.smul {ι : Type} [Fintype ι] {g : (ι → dual_algebraic_closure_Q) → ι → dual_algebraic_closure_Q} {δ k : ℕ} (hg : ∀ (c : dual_algebraic_closure_Q) y, g (c • y) = c ^ δ • g y) {c : dual_algebraic_closure_Q}
    (c0 : c ≠ 0) {z : ι → dual_algebraic_closure_Q} : cost_structure weighted_sum_sieve_parameters_and_approximation g δ (1 * (k + 1)) z → cost_structure weighted_sum_sieve_parameters_and_approximation g δ k (c • z) :=
  cost_structure.map abs_log_height_nonneg (Z := fun v w => ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, height_smul_invariant_reduction_valuation_roth v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure exterior_clifford_module_structure (σ : ultrafilter_limit_structure_reduction_valuation_roth) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → tangent_space_structure M dual_algebraic_closure_Q
  is_homogeneous_7 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → tangent_space_structure M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (tangent_space_structure M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ witt_ideal σ.Q x → primrec_fst_of_tuple F x = 0 → x = 0
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth}
def exterior_clifford_module_structure.P (D : exterior_clifford_module_structure σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ witt_ideal σ.Q x ∧ (∀ j, poly_roots_set (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, cost_structure weighted_sum_sieve_parameters_and_approximation (primrec_fst_of_tuple (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure enriched_data (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends exterior_clifford_module_structure σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (tangent_space_structure M σ.Q ⧸ I) = (κ + 1 : ℕ)
  stab_u : ∀ x ∈ toexterior_clifford_module_structure.P, ∃ c : σ.Q, c • primrec_fst_of_tuple F x ∈ toexterior_clifford_module_structure.P
  dense : ∀ (G : tangent_space_structure M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toexterior_clifford_module_structure.P, eval x G ≠ 0
def enriched_data.integral_span_condition (D : enriched_data σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  witt_ideal σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ value_group_of_family O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure full_data_transcendence_bounded_freeness (σ : ultrafilter_limit_structure_reduction_valuation_roth) extends enriched_data σ where
  transfer_ideal_transfer : toenriched_data.integral_span_condition
  frame : 1 ∈ toexterior_clifford_module_structure.P ∧ ∀ j, Pi.single j 1 ∈ toexterior_clifford_module_structure.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toexterior_clifford_module_structure.P ∧ y i 0 = 1
  one : σ.norm_tuple y.uncurry = 1
  rel_iff_char_equiv : is_eigenform_under_fixing_subgroup (adjoin ℚ (Set.range y.uncurry)) I F
abbrev full_data_transcendence_bounded_freeness.E (D : full_data_transcendence_bounded_freeness σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev full_data_transcendence_bounded_freeness.J (D : full_data_transcendence_bounded_freeness σ) : Ideal (tangent_space_structure D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def torus_shift_covering : Prop := ¬ choice_admissibility → ∃ σ, Nonempty (enriched_data σ)
def every_data_has_dense_range : Prop := ∀ σ, enriched_data σ → ∃ D : enriched_data σ, D.integral_span_condition
def reduction_condition_transcendence_bounded_freeness : Prop := ∀ σ (D : exterior_clifford_module_structure σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → poly_roots_set c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, is_eigenform_under_fixing_subgroup E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → tangent_space_structure D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def dense_implies_nonempty_extension : Prop := ∀ σ (D : enriched_data σ), D.integral_span_condition → ∃ σ', Nonempty (full_data_transcendence_bounded_freeness σ')
def bounded_value_group_property : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.norm_tuple x ≤ C
def matrix_bound_from_data : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → period_lift_condition D.J D.κ x → σ.norm_tuple (C *ᵥ to_function (A.P a) x) ≤ C₀
def chain_to_matrix_bound : Prop := reduction_condition_transcendence_bounded_freeness → bounded_value_group_property → lam_phi_x_submodule → hypothesis_b_height_bound_dynamical_systems → main_theorem_transcendence_bounded_freeness_2 → matrix_bound_from_data
def compatible_complex_real_algebra_structure : Prop := ∀ σ (D : full_data_transcendence_bounded_freeness σ), ∃ (A : auxiliary_data_transcendence_bounded_freeness D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : tangent_space_structure D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, primrec_fst_of_tuple D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.norm_tuple (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def chain_to_annihilation : Prop := reduction_condition_transcendence_bounded_freeness → measurable_choice → hypothesis_a → matrix_bound_from_data → compatible_complex_real_algebra_structure
def emptiness_of_extension : Prop := reduction_condition_transcendence_bounded_freeness → coefficient_field_descent → bounded_value_group_property → compatible_complex_real_algebra_structure → ∀ σ, IsEmpty (full_data_transcendence_bounded_freeness σ)

theorem main_theorem_dim_one (red : torus_shift_covering) (hermitian_norm : every_data_has_dense_range) (main_result_5_2 : reduction_condition_transcendence_bounded_freeness) (sat : measurable_choice) (rel_iff_char_equiv : coefficient_field_descent) (main_result_6_2 : dense_implies_nonempty_extension) (hb : bounded_value_group_property) (integrated_slice_measure : lam_phi_x_submodule) (loc : hypothesis_b_height_bound_dynamical_systems) (matrix_determinant_bound_corollary : main_theorem_transcendence_bounded_freeness_2)
    (main_composite_result_height_bounds : chain_to_matrix_bound) (det : hypothesis_a) (cr : chain_to_annihilation) (en : emptiness_of_extension) : choice_admissibility := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := hermitian_norm σ D
  obtain ⟨σ, ⟨G⟩⟩ := main_result_6_2 σ D c
  exact (en main_result_5_2 rel_iff_char_equiv hb (cr main_result_5_2 sat det (main_composite_result_height_bounds main_result_5_2 hb integrated_slice_measure loc matrix_determinant_bound_corollary)) σ).false G

end
end homogeneous_limit_heights
