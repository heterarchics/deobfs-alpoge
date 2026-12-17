import Proofs.diophantine_axiom_framework
import Proofs.valuation_derivation_bound
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace axiom_dimension_formula

theorem support_constraint (index_degree : diophantine_full_statement_extends_hypotheses) {s N c d : ℕ} {L : Type} [Field L] {F : approximate_eigen_valuation s N L} (h : strong_effective_nullstellensatz_c c (logHeight_sum_bound d F)) (t : ∃ I, (jacobian_coefficient_matrix I F).det ≠ 0) :
    ramification_condition_ramification_uniformization c d ⊤ F := by
  let e : L →+* (⊤ : ValuationSubring L) := (RingHom.id L).codRestrict _ fun _ => ValuationSubring.mem_top _
  have e1 : (⊤ : ValuationSubring L).subtype.comp e = RingHom.id L := RingHom.ext fun _ => rfl
  obtain ⟨j, -, hj⟩ := (index_degree.logHeight_sum_bound s N d).1
  have e2 : logHeight_sum_bound d (map e F) = span_2 e (logHeight_sum_bound d F) := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [hj, span_2, coeff_map, coeff_map, hj]
  have r : frobenius_energy_measure c (logHeight_sum_bound d F) := fun k _ φ x o => by
    obtain ⟨ι, κ, u, -, z⟩ := h k φ x o
    exact ⟨ι, κ, right_ne_zero_of_mul (by rwa [eval₂_mul] at z)⟩
  obtain ⟨I, hI⟩ := t
  refine ⟨map e F, by rw [map_map, e1, map_id], e2 ▸ (((index_degree.gen N L _ (logHeight_sum_bound d F)).2.2.2 _ e).2.2.1 c).1 r, I, ?_⟩
  rw [((index_degree.matrix_substitution_polynomial s N L F).2.2.2.2.2.1 _ e).2.2.1 I]
  have u := (Ne.isUnit hI).map e
  rw [RingHom.map_det] at u
  exact u

end axiom_dimension_formula
open derivation_frame_existence.valuation_derivation_decomposition

theorem finite_set_valuation_frame_implication_chain : diophantine_full_statement_extends_hypotheses → derivation_frame_existence.derivation_axioms → derivation_coefficient_control → Base → derivation_frame_existence.global_frame_existence_property → derivation_frame_existence.logarithmic_derivative_decomposition → variant_with_algebraic_independence → reduction_to_finite_valuation_sets → main_frame_existence_theorem := by
  intro index_degree fourier_transform_sum_a_identity sl b_prime_anticommutes_with_a nd ld ci d_tau_bound_inequality s' N n d a' b' c₀ θ 𝒞 membership_predicate_from_set_family k K _ _ _ _ F 𝒯 predicate_pullback_along_sigma fin mod
  have pointwise_subset_of_family_eq := index_degree.matrix_substitution_polynomial s' N
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have block_projection_clm := (𝒞.field K _ (algebraMap K (AlgebraicClosure K)) F).2 predicate_pullback_along_sigma
  obtain ⟨p, τ, g1, full_sum_bounds_and_degree_inequality, ind, s1, hD⟩ := b_prime_anticommutes_with_a s' N (N - (n + 1)) d k K F (axiom_dimension_formula.support_constraint index_degree (𝒞.basic _ _ block_projection_clm).2.1.2.1 (𝒞.basic _ _ block_projection_clm).2.2)
  obtain ⟨q, g, hs, hO⟩ := d_tau_bound_inequality s' N (N - (n + 1)) d k K F 𝒯 (𝒞.basic K F predicate_pullback_along_sigma).1 fin mod
  generalize map (algebraMap K (AlgebraicClosure K)) F = mobius_transformations_list at s1 hD hs hO block_projection_clm ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_substitution_polynomial g1.val mobius_transformations_list).coeff α) := fun α => ((fourier_transform_sum_a_identity k _).1 _ _).2 fun D h => by
    rw [← ((pointwise_subset_of_family_eq _ (matrix_substitution_polynomial g1.val mobius_transformations_list)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : one_2 τ i = 1 := Fin.cases (motive := fun i => one_2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, matrix_substitution_polynomial (g1⁻¹ * g j).val (matrix_substitution_polynomial g1.val mobius_transformations_list) = matrix_substitution_polynomial (g j).val mobius_transformations_list := fun j => by
    rw [(pointwise_subset_of_family_eq _ mobius_transformations_list).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci s' N n d a' b' c₀ θ 𝒞 membership_predicate_from_set_family p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (matrix_substitution_polynomial g1.val mobius_transformations_list)
    (fun j => g1⁻¹ * g j) p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    (𝒞.move _ mobius_transformations_list g1 block_projection_clm)
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ mobius_transformations_list g1 full_sum_bounds_and_degree_inequality s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : good_reduction_over_subfield k ⊤ (matrix_substitution_polynomial g1.val mobius_transformations_list) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, algebra_map_commutes_with] at core
  obtain ⟨r, f, pair_zero_eq_eq, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, pair_zero_eq_eq, alg, fun O fiber_over_set => hn O _ ?_⟩
  rintro O' rfl i
  have over_k_op : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact fiber_over_set a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' over_k_op i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' over_k_op hT
    obtain ⟨α, M', period_matrix_col0, period_matrix_col1⟩ := c2 j good
    choose c c1 matrix_divisibility_implies_subspace_preservation using hc
    refine main_theorem_dim_one z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (period_matrix_col1 D b).trans (matrix_divisibility_implies_subspace_preservation (α b) D)) period_matrix_col0
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 matrix_divisibility_implies_subspace_preservation using fun b => ld k K O' (y b) over_k_op
    refine main_theorem_dim_one (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_divisibility_implies_subspace_preservation b D)).trans (sum_decompose_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end ideal_saturation_main_theorems
