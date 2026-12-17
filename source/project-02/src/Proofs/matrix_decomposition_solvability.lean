import Proofs.lattice_height_quadratic_forms
import Proofs.peak_norm_periodic_bounds
import Proofs.polarized_block_diagonal
import Proofs.affine_morphism_lift
import Proofs.diophantine_lattice_transfer
import Proofs.matrix_mod_n_representation

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace matrix_quadratic_forms

open Matrix Module NumberField IntermediateField

private theorem exists_matrix_decomposition {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ)
    (E : Matrix κ κ ℤ) :
    ∃ t, additive_closure_bound_property j E t := by
  obtain ⟨s, hs⟩ : (integer_centralizer_subring j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (twisted_trace_form E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (twisted_trace_form E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem number_field_integral_group_algebra_solvability {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] (A : proper_integral_group_obj K) : algebra_solvability_property A :=
    fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (uniform_boundedness_holds K A).1
  obtain ⟨Ω, fac, -⟩ :=
    lattice_existence_with_height_bound (finrank ℚ K + topological_krull_dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _
    _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.schematization_data
  obtain ⟨j, galois_action_period, pr⟩ := exists_polarization_decomposition fac.1
  obtain ⟨t, span⟩ := exists_matrix_decomposition j (-J _ ℤ)
  replace span :=
    span.mono (le_self_add
    (b := Fintype.card (Fin (8 * topological_krull_dim A) ⊕ Fin (8 * topological_krull_dim A))))
  obtain ⟨H, -, f⟩ := matrix_idempotent_bound
  obtain ⟨I, -, i⟩ := main_implication_matrix_quadratic_forms group_action_matrix_integer_sum_existence
  obtain ⟨χ, hχ⟩ := (main_conjecture_statement_matrix_quadratic_forms_7 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ trace_pairing_representative F.complex d := ⟨_, Nat.factorial_pos _,
    lattice_bijection_property.diophantine_bound_lattice_transfer fac F.period_complex F.kernel galois_action_period (valid_polarization_structure.diophantine_bound_lattice_transfer pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E k := ⟨_, by positivity,
    lattice_scaling_property.diophantine_bound_from_lattice (fac.polarization_gives_lattice_property galois_action_period (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.period_complex F.kernel⟩
  obtain ⟨E', h_k_exists, inv⟩ :=
    i _ _ F.complex F.law χ E (d + k + Fintype.card (frobenius_energy_measure (topological_krull_dim A))) le_add_self
    (dual.congruence_divisibility_trans (Nat.dvd_factorial d₀ (by omega))) (hE.congruence_divisibility_trans (Nat.dvd_factorial k₀ (by omega)))
    (polarization_transfer_matrix_quadratic_forms_3 K A e _ F χ hχ E _ hE) fun s a ha => (abelian_variety_isomorphism_criterion K A A e _ F F a ha).1 s
  exact ⟨_, F.surjective_onto_interval hχ h_k_exists (Nat.factorial_ne_zero _) inv⟩

private theorem computable_partial_sum_algebraic_independence_bounding {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ →
    ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computable_function_closure_alt.computable_list_sum_computable_function_closure_alt (computable_function_closure_alt.computable_list_map_computable_function_closure_alt
    (computable_function_closure_alt.computable_list_range_computable_function_closure_alt hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_iterated_construction {M : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (cumulative_complexity_bound M C) := by
  have p : Computable factorial_power_bound_matrix_quadratic_forms_2 := by
    unfold factorial_power_bound_matrix_quadratic_forms_2
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable discriminant_bound_number_field.degree_bound_explicit := by
    unfold discriminant_bound_number_field.degree_bound_explicit
    fun_prop
  have D := d.comp (computable_function_closure_alt.computable_add_computable_function_closure_alt p (computable_partial_sum_algebraic_independence_bounding n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (hM.comp .snd) .snd
  exact computable_function_closure_alt.computable_add_computable_function_closure_alt D (computable_partial_sum_algebraic_independence_bounding n (computable_function_closure_alt.computable_add_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt q q)
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt q q))
    (computable_partial_sum_algebraic_independence_bounding (computable_function_closure_alt.computable_add_computable_function_closure_alt (D.comp .fst) (.const 1))
      (hC.comp (computable_function_closure_alt.computable_snd_computable_function_closure_alt .fst) .snd).to₂)).to₂)

end matrix_quadratic_forms
