import Proofs.derivation_quadratic_form

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace derivation_frame_existence
namespace valuation_derivation_decomposition

theorem main_theorem_dim_one {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {s : L} {ι : Type} [Fintype ι] (z : ι → K) (c : Fin p → ι → L)
    (M : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i)))
    (h4 : O.valuation s ≤ O.valuation M.det ^ m) : choice_admissibility k O Z τ m s :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M,
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4⟩

theorem sum_decompose_sigma {L : Type} [Field L] {p : ℕ} {q : Fin p → ℕ} (c w : ∀ b, Fin (q b) → L) (b : Fin p) :
    ∑ i, c b i * w b i = ∑ x : Σ b, Fin (q b), (if x.1 = b then c x.1 x.2 else 0) * w x.1 x.2 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b (fun b' _ ne => Finset.sum_eq_zero fun i _ => by simp [ne])
    fun h => absurd (Finset.mem_univ b) h]
  simp

theorem algebra_map_commutes_with {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} (τ : Fin p → K) (i : Fin (p + 1)) :
    one_2 (fun a => algebraMap K L (τ a)) i = algebraMap K L (one_2 τ i) :=
  Fin.cases (motive := fun i => one_2 (fun a => algebraMap K L (τ a)) i = algebraMap K L (one_2 τ i))
    (map_one (algebraMap K L)).symm (fun _ => rfl) i

end valuation_derivation_decomposition
open valuation_derivation_decomposition

theorem finite_set_valuation_frame_implication_chain : subst_operational_identities → derivation_axioms → derivation_coefficient_control → Base → global_frame_existence_property → logarithmic_derivative_decomposition → variant_with_algebraic_independence → reduction_to_finite_valuation_sets → main_frame_existence_theorem := by
  intro pointwise_subset_of_family_eq fourier_transform_sum_a_identity sl b_prime_anticommutes_with_a nd ld ci d_tau_bound_inequality n d k K _ _ _ _ F 𝒯 d3 hF sF fin mod
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, τ, g1, full_sum_bounds_and_degree_inequality, ind, s1, hD⟩ := b_prime_anticommutes_with_a n d k K F d3 hF sF
  obtain ⟨q, g, hs, hO⟩ := d_tau_bound_inequality n d k K F 𝒯 d3 hF fin mod
  have hL := hF.map (algebraMap K (AlgebraicClosure K))
  have antisymmetric_bilinear_form := ((pointwise_subset_of_family_eq n K F).2.2.2.2.2.1 _ (algebraMap K (AlgebraicClosure K))).2.2.2.2 sF
  generalize map (algebraMap K (AlgebraicClosure K)) F = mobius_transformations_list at s1 hD hs hO hL antisymmetric_bilinear_form ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((subst g1.val mobius_transformations_list).coeff α) := fun α => ((fourier_transform_sum_a_identity k _).1 _ _).2 fun D h => by
    rw [← ((pointwise_subset_of_family_eq n _ (subst g1.val mobius_transformations_list)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : one_2 τ i = 1 := Fin.cases (motive := fun i => one_2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, subst (g1⁻¹ * g j).val (subst g1.val mobius_transformations_list) = subst (g j).val mobius_transformations_list := fun j => by
    rw [(pointwise_subset_of_family_eq n _ mobius_transformations_list).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci n d p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (subst g1.val mobius_transformations_list)
    (fun j => g1⁻¹ * g j) d3 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    ((pointwise_subset_of_family_eq n _ mobius_transformations_list).2.2.1 _ d hL) ((pointwise_subset_of_family_eq n _ mobius_transformations_list).2.2.2.2.1 g1 antisymmetric_bilinear_form)
    (fun D Y h => (hD D).2 ((sl n k _ ⊤ mobius_transformations_list g1 full_sum_bounds_and_degree_inequality s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : good_reduction_over_subfield k ⊤ (subst g1.val mobius_transformations_list) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl n k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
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

end derivation_frame_existence
