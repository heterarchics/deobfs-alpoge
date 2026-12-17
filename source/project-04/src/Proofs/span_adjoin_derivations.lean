import Proofs.witt_vector_differential_ideal
import Proofs.span_valuation_criterion
import Proofs.field_extension_generation
import Proofs.ceiling_div_dvr_ideals
set_option autoImplicit false

namespace transcendence_main_conjectures.divisor_filtered_submodules.C
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set Filter derivation_approximation_framework derivation_approximation_framework.adjoin_approximation_transfer
open derivation_approximation_framework.reduction_mod_ideal_transfer (m_theorem)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem span_adjoin_derivations_eq_top (lim : derivation_approximation_framework.degree_preservation_embedding) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (tag_of : derivation_approximation_framework.uniform_bounded_property) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) [Algebra dual_algebraic_closure_Q k]
    (monotone_in_g_independence_valuation : field_extension_finitely_generated dual_algebraic_closure_Q k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (degree_bound_s : g ≠ 0)
    (kernel_induced_distance : type_g D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | type_g D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have exponential_growth_bound_height_bound_thue_siegel := f.fg
  classical
  let _ : Algebra dual_algebraic_closure_Q K := ((algebraMap k K).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, monomial_eval_polynomial_representation_degree⟩ := basis_2 monotone_in_g_independence_valuation
  obtain ⟨lift_to_zmod_p_pow, factorial_bound_le⟩ := derivation_approximation_framework.adjoin_approximation_transfer.sub_2 f.tb
  have := f.fin
  have : IsScalarTower dual_algebraic_closure_Q (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have h_finitely_generated_2 : field_extension_finitely_generated dual_algebraic_closure_Q (adjoin k (range z)) := field_extension_finitely_generated.trans monotone_in_g_independence_valuation lift_to_zmod_p_pow
  have fK' : field_extension_finitely_generated dual_algebraic_closure_Q K := field_extension_finitely_generated.trans monotone_in_g_independence_valuation exponential_growth_bound_height_bound_thue_siegel
  have := m_theorem h_finitely_generated_2
  have := m_theorem fK'
  obtain ⟨Z, h_basis_4, derivation_pair_in_closure, total_scale⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis dual_algebraic_closure_Q Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, transcendence_basis_glue monomial_eval_polynomial_representation_degree factorial_bound_le, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q _ h_finitely_generated_2 _ Z h_basis_4).1
  obtain ⟨D₁, f₁, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨derivation_pair_in_closure, congrFun total_scale⟩)]
    exact transcendence_basis_glue monomial_eval_polynomial_representation_degree f.tb)).1
  have r := (rel dual_algebraic_closure_Q k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [total_scale]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (derivation_pair_in_closure i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := tag_of k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  obtain ⟨M, quadratic_form_expr, ceil_ratio_k, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span dual_algebraic_closure_Q (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((span_extension_criterion_span_transcendence_basis_valuation red f₀ f₁ (span_scaled_basis_is_top b d0) (pow_ne_zero _ degree_bound_s) l.succ_pos quadratic_form_expr ceil_ratio_k (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x max_valuation => fun O o π u => ?_))
  have o' : derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O := o.val_tendsto_inf
  have h1 := height_one_le_derivation_approximation_framework z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := derivation_approximation_framework.mv_poly_degree_and_algebraic_closure.ceiling_div_add_subadditive m 1 (μ O)
    have := derivation_approximation_framework.mv_poly_degree_and_algebraic_closure.limit_height_le_a 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (kernel_induced_distance O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have h_beta_3 : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := pred_submodule D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) dual_algebraic_closure_Q o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show cone_small_valuation D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (scaled_tau_function h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (derivation_pair_in_closure i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun total_scale i)).trans_le (valuation_le_height z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (valuation_le_height b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ h_beta_3 ?_ x max_valuation).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h_beta_3)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => cone_small_valuation.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := pred_submodule D₁ _ _ dual_algebraic_closure_Q o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : cone_small_valuation D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((valuation_le_height z O i).trans h.ge), by
    rw [show wronskian_det_derivation_valuation_bounds_6 D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem limit_property_implies_w0_condition (lim : derivation_approximation_framework.degree_preservation_embedding) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (tag_of : derivation_approximation_framework.uniform_bounded_property) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) : transcendence_main_conjectures.C.linear_witness_implies_w0_condition := by
  rintro k K _ _ _ _ exponential_growth_bound_height_bound_thue_siegel σ _ _ z D f _ μ l monotone_in_g_independence_valuation _ ⟨le_E_j, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := C_implies_main_result k K exponential_growth_bound_height_bound_thue_siegel σ z D f
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k K exponential_growth_bound_height_bound_thue_siegel σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, type_g D' μ a w (x * c ^ a) ↔ type_g D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := span_adjoin_derivations_eq_top lim rel tag_of lifted_char_poly_eval f' monotone_in_g_independence_valuation (mul_ne_zero n (pow_ne_zero l c0))
    (derivation_power_rule_divisor_conditions_and_filtered_submodules differential_ideal_condition_holds_algebraic_independence_transfer_4 f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine derivation_approximation_framework.iterated_kernel_field_generation.cubic_growth_dominance (transcendence_main_conjectures.C.C_valuation_submodule_constructions_2 D μ) (((r μ 0).1 _).2 C.degree_bound_s) (range_mul_product C_implies_main_result differential_ideal_condition_holds_algebraic_independence_transfer_4 f μ) y (c := Fintype.card σ + 1) le_E_j n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | type_g D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (transcendence_main_conjectures.C.C_valuation_submodule_constructions_2 D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end transcendence_main_conjectures.divisor_filtered_submodules.C
