import Proofs.fiberwise_factorization_shift

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (leading_term_at_k)
open discriminant_fiber_algebra (denominator_2 order_gap_property quadratic_extension_data adjoin_element_of_sequence shift)

private lemma root_preservation_under_algebra_map {A : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : A} {u : integral_data k d}
    (h : denominator_2 u.1 φ f = 0) (x : A →ₐ[ℂ] ℂ) : (u.F (x φ)).IsRoot (x f) := by
  have hx := congrArg x h
  simp only [denominator_2, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero, smul_eq_mul] at hx
  simpa [integral_data.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc] using hx

private lemma separability_from_cardinality_and_inj_on {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : integral_data k d} {T : ℂ}
    (f_is_additive : discriminant_fiber_algebra.discriminant_and_separability) (hA : order_gap_property A γ) (hk : 0 < k) (hu : quadratic_extension_data φ f u)
    (hcard : k ≤ (adjoin_element_of_sequence φ T).ncard) (hinj : InjOn (fun x => x f) (adjoin_element_of_sequence φ T)) : (u.F T).Separable := by
  classical
  obtain ⟨-, -, hfin, hF⟩ := f_is_additive A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree, -⟩ := (hF d u hu.2.2.1).2 T
  have kernel_nonzero : u.F T ≠ 0 := h_nat_degree_bound_3.ne_zero
  have hs : ((hfin T).toFinset.image fun x => x f).card = (adjoin_element_of_sequence φ T).ncard := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj),
      Set.ncard_eq_toFinset_card _ (hfin T)]
  have hsub : ((hfin T).toFinset.image fun x => x f) ⊆ (u.F T).roots.toFinset := by
    intro y hy
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots kernel_nonzero]
    have := root_preservation_under_algebra_map hu.2.2.1 x
    rwa [show x φ = T from hx] at this
  have h1 := Finset.card_le_card hsub
  have h2 := Multiset.toFinset_card_le (u.F T).roots
  have h3 := Polynomial.card_roots' (u.F T)
  have hnd : (u.F T).roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  exact (nodup_roots_iff_of_splits kernel_nonzero (IsAlgClosed.splits _)).mp hnd

private lemma aeval_eval_coincidence {k : ℕ} (Q : MvPolynomial (Fin k) ℂ) (p : Fin k → ℂ) :
    MvPolynomial.aeval (fun j (q : Fin k → ℂ) => q j) Q p = MvPolynomial.eval p Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

private lemma nonzero_eval_implies_nonzero_poly {k : ℕ} {Q : MvPolynomial (Fin k) ℂ} {p : Fin k → ℂ}
    (h : MvPolynomial.eval p Q ≠ 0) : Q ≠ 0 := by
  rintro rfl
  simp at h

theorem implies_generic_factorization_holds : implies_generic_factorization := by
  intro e weighted_monomial_function last_component_3 hsep g n k d M a' hM hk hd
  obtain ⟨hC, existence_special_eigenvector⟩ := hM
  have transition_matrix_existence : 0 < k := by omega
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := e.lattice_reduction_axioms g ℂ M.tostep_function_structure_matrix_step_filtration_foundations hC
  have hA : order_gap_property M.ring g := e.subalgebra_genus_properties_2.1 g M.tostep_function_structure_matrix_step_filtration_foundations hC
  have hmono : ∀ (j : ℕ) (b : Fin j → ℂ), 2 * g ≤ j →
      shift M.tostep_function_structure_matrix_step_filtration_foundations j b ∈ M.ring ∧ leading_term_at_k j (shift M.tostep_function_structure_matrix_step_filtration_foundations j b) :=
    fun j b hj => (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.2.1 j hj _).2 ⟨b, rfl⟩
  let f : M.ring := ⟨_, (hmono (k + 1) a' (by omega)).1⟩
  let φ : (Fin k → ℂ) → M.ring := fun a => ⟨_, (hmono k a (by omega)).1⟩
  have intertwining_structured_decomposition_partition_3 := e.points ℂ g M.tostep_function_structure_matrix_step_filtration_foundations hC
  choose x hx using fun i => (intertwining_structured_decomposition_partition_3.2 (M.val i) (existence_special_eigenvector i)).1
  have complex_sign_to_zmod2 : ∀ a (v : resolution_configuration_properties k d n), shift_pair_condition M a a' v → ∀ i, v.2 i = (x i (φ a), x i f) := by
    intro a v frame_derivative_formula i
    rw [frame_derivative_formula.2 i, hx, hx]
  have injective_implication : Function.Injective M.val → Function.Injective x := by
    intro hinj i j hij
    apply hinj
    funext l
    have hl := congrArg (fun χ : M.ring →ₐ[ℂ] ℂ => χ ⟨M.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩) hij
    simp only [hx] at hl
    rwa [(intertwining_structured_decomposition_partition_3.2 _ (existence_special_eigenvector i)).2.1 l, (intertwining_structured_decomposition_partition_3.2 _ (existence_special_eigenvector j)).2.1 l] at hl
  let S : Subalgebra ℂ ((Fin k → ℂ) → ℂ) := (MvPolynomial.aeval fun j (q : Fin k → ℂ) => q j).range
  have hconst : ∀ c : ℂ, (fun _ : Fin k → ℂ => c) ∈ S := fun c =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.C c, by ext p; rw [aeval_eval_coincidence]; simp⟩
  have hypothesis_name : ∀ j, (fun p : Fin k → ℂ => p j) ∈ S := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, by ext p; rw [aeval_eval_coincidence]; simp⟩
  have coefficients_realizable_as_mvpolynomials : ∀ h ∈ S, ∃ Q : MvPolynomial (Fin k) ℂ, ∀ p, h p = MvPolynomial.eval p Q := by
    rintro h ⟨Q, rfl⟩
    exact ⟨Q, fun p => aeval_eval_coincidence Q p⟩
  obtain ⟨u, h_embedding, τ, -, -, -, hu⟩ := weighted_monomial_function g n k d (Fin k → ℂ) S M.cardinality_delta_norm_bounds (fun _ => M) id (fun _ => a') transition_matrix_existence
    (by omega) hd (fun _ => ⟨⟨hC, existence_special_eigenvector⟩, rfl⟩) (fun _ => hconst _) hypothesis_name (fun _ => hconst _)
  let M₀ : extended_curve_data ℂ g 0 := ⟨M.tostep_function_structure_matrix_step_filtration_foundations, Fin.elim0⟩
  obtain ⟨u₀, lattice_height_bound_2, alg_hom, -, -, -, h_u0_le_u⟩ := weighted_monomial_function g 0 k d (Fin k → ℂ) S M.cardinality_delta_norm_bounds (fun _ => M₀) id (fun _ => a') transition_matrix_existence
    (by omega) hd (fun _ => ⟨⟨hC, fun i => i.elim0⟩, rfl⟩) (fun _ => hconst _) hypothesis_name (fun _ => hconst _)
  choose coefficients_realizable algebra_map_in_graded_ideal using fun i => coefficients_realizable_as_mvpolynomials _ (τ i).2
  obtain ⟨Θ, hΘ⟩ := coefficients_realizable_as_mvpolynomials _ lattice_height_bound_2.2
  by_cases hic : IsIntegrallyClosed M.ring
  swap
  · refine ⟨1, one_ne_zero, fun a v _ frame_derivative_formula => ?_⟩
    have hN := (e.conclusion_f_2 M.ring g k d (φ a) f v.1 hA transition_matrix_existence (frame_derivative_formula.1 (φ a) f rfl rfl)).1
    exact ⟨fun h => absurd (hN.1 h) hic, ⟨fun h => absurd (hN.1 h.1) hic, fun h => absurd h.1 hic⟩,
      fun h => absurd h.1 hic⟩
  obtain ⟨φ₁, hφ₁, commutator_in_r⟩ := e.conclusion_g_2 g k M.tostep_function_structure_matrix_step_filtration_foundations hC hic hk
  obtain ⟨a₁, ha₁⟩ := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.2.1 k (by omega) φ₁.1).1 ⟨φ₁.2, hφ₁⟩
  have h_cast_nonneg_3 : Θ ≠ 0 := by
    apply nonzero_eval_implies_nonzero_poly (p := a₁)
    rw [← hΘ]
    apply (h_u0_le_u a₁).2.1.2
    have frame_derivative_formula := ((h_u0_le_u a₁).1 (u₀ a₁)).2 rfl
    exact ⟨(e.conclusion_f_2 M.ring g k d φ₁ f (u₀ a₁).1 hA transition_matrix_existence (frame_derivative_formula.1 φ₁ f ha₁ rfl)).2.2 hic commutator_in_r,
      fun i => i.elim0, fun i => i.elim0⟩
  have cone_satisfaction : ∀ a, MvPolynomial.eval a Θ ≠ 0 → (u a).1.good_function_structure_probabilistic_independence_bounds := by
    intro a h
    have frame_derivative_formula := ((hu a).1 (u a)).2 rfl
    have h0 : ((u a).1, (Fin.elim0 : Fin 0 → ℂ × ℂ)) = u₀ a := ((h_u0_le_u a).1 _).1 ⟨frame_derivative_formula.1, fun i => i.elim0⟩
    have h1 := (h_u0_le_u a).2.1.1 (by rw [hΘ]; exact h)
    rw [← h0] at h1
    exact h1.1
  have h_nonzero_7 : ∀ i, coefficients_realizable i ≠ 0 := by
    intro i
    obtain ⟨φ₂, hφ₂, hcard, hinj⟩ := last_component_3 g k M.tostep_function_structure_matrix_step_filtration_foundations (x i) f hC hic hk (hmono (k + 1) a' (by omega)).2
    obtain ⟨a₂, ha₂⟩ := (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2.2.1 k (by omega) φ₂.1).1 ⟨φ₂.2, hφ₂⟩
    apply nonzero_eval_implies_nonzero_poly (p := a₂)
    rw [← algebra_map_in_graded_ideal]
    apply ((hu a₂).2.2 i).2.2
    have frame_derivative_formula := ((hu a₂).1 (u a₂)).2 rfl
    have hφ : φ₂ = φ a₂ := Subtype.ext ha₂
    rw [complex_sign_to_zmod2 a₂ _ frame_derivative_formula i, ← hφ]
    exact separability_from_cardinality_and_inj_on e.disc_and_sep hA transition_matrix_existence (frame_derivative_formula.1 φ₂ f ha₂ rfl) hcard hinj
  obtain ⟨B, -, hB, -⟩ := (e.subalgebra_genus_properties_2.2 M.ring g hA).2.2.2
  obtain ⟨Qs, h_qs_ne_zero, hQs⟩ := (hsep g k M.tostep_function_structure_matrix_step_filtration_foundations hC (by omega)).2 B (range x) hB (finite_range x)
  refine ⟨Θ * Qs * ∏ i, coefficients_realizable i,
    mul_ne_zero (mul_ne_zero h_cast_nonneg_3 h_qs_ne_zero) (Finset.prod_ne_zero_iff.2 fun i _ => h_nonzero_7 i), ?_⟩
  intro a v hQ frame_derivative_formula
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hQ
  obtain ⟨⟨h_qp_pair, h_q_lt_two_pow⟩, hQP⟩ := hQ
  obtain rfl := ((hu a).1 v).1 frame_derivative_formula
  have hN := (e.conclusion_f_2 M.ring g k d (φ a) f (u a).1 hA transition_matrix_existence (frame_derivative_formula.1 (φ a) f rfl rfl)).1
  have h_separable_9 : ∀ i, ((u a).1.F ((u a).2 i).1).Separable := fun i =>
    ((hu a).2.2 i).2.1 (by rw [algebra_map_in_graded_ideal]; exact hQP i (Finset.mem_univ i))
  have hfst : Function.Injective M.val → Function.Injective fun i => ((u a).2 i).1 := by
    intro hinj i j hij
    simp only [complex_sign_to_zmod2 a _ frame_derivative_formula] at hij
    exact injective_implication hinj (hQs a (φ a) h_q_lt_two_pow rfl (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) hij)
  refine ⟨fun _ => h_separable_9, ⟨fun h => ⟨hic, ?_⟩, fun h => ⟨hN.2 hic, ?_⟩⟩,
    fun h => ⟨cone_satisfaction a h_qp_pair, fun i => ⟨mem_univ _, h_separable_9 i, ((hu a).2.2 i).1⟩, hfst h.2⟩⟩
  · intro i j hij
    apply h.2
    rw [frame_derivative_formula.2 i, frame_derivative_formula.2 j, hij]
  · intro i j hij
    exact hfst h.2 (congrArg Prod.fst hij)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
