import Proofs.irreducibility_framework
import Proofs.valuation_derivation_bound
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence Matrix

namespace ideal_saturation_main_theorems
namespace diophantine_approximation_property_2
open derivation_frame_existence.valuation_derivation_decomposition

def diophantine_approximation_property (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : approximate_eigen_valuation s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  good_polynomial_structure_ideal_saturation_main_theorems n d a b F → (∀ (D : Derivation k L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, ramification_condition_ramification_uniformization (N - (n + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ (α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrix_substitution_polynomial (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O

theorem diophantine_property_over_alg_closed (ci : prop_algebraically_independent_condition) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @diophantine_approximation_property ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem diophantine_transfer {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (one_2 τ i) * rel_prod_x π (fun t => M' (I t)) ∈ O) : integral_condition_over_extension k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem from_avg (o : auxiliary_data_spectral_sl2_analytic) (nd : prop_descent_to_base_field) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : diophantine_approximation_property k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : approximate_eigen_valuation s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (index_three : 0 < b')
    (predicate_pullback_along_sigma : good_polynomial_structure_ideal_saturation_main_theorems n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → generic_integral_reduction (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → integral_condition_over_base k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have pointwise_subset_of_family_eq := o.matrix_substitution_polynomial s' N
  have sl := o.covering_slice
  have block_projection_clm := ((o.h_invariance_props s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 predicate_pullback_along_sigma
  have block_assembly_clm := (o.h_invariance_props s' N n d a' b' _ _).1 block_projection_clm
  obtain ⟨p, τ, g1, full_sum_bounds_and_degree_inequality, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F block_assembly_clm.2.2
  obtain ⟨q, g, hs, hO⟩ := o.consistent_selection_sum s' N (N - (n + 1)) d k K F 𝒯 predicate_pullback_along_sigma.additive_map_vanishes_on_closure fin mod
  have h_defect_fn := (block_assembly_clm.1 g1).1
  clear block_assembly_clm block_projection_clm
  generalize map (algebraMap K (AlgebraicClosure K)) F = mobius_transformations_list at s1 hD hs hO h_defect_fn ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_substitution_polynomial g1.val mobius_transformations_list).coeff α) := fun α => ((o.derivation_axioms_2 k _).1 _ _).2 fun D h => by
    rw [← ((pointwise_subset_of_family_eq _ (matrix_substitution_polynomial g1.val mobius_transformations_list)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : one_2 τ i = 1 := Fin.cases (motive := fun i => one_2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold rel_prod_x
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, matrix_substitution_polynomial (g1⁻¹ * g j).val (matrix_substitution_polynomial g1.val mobius_transformations_list) = matrix_substitution_polynomial (g j).val mobius_transformations_list := fun j => by
    rw [(pointwise_subset_of_family_eq _ mobius_transformations_list).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, pi_ne_zero_3, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (matrix_substitution_polynomial g1.val mobius_transformations_list)
    (fun j => g1⁻¹ * g j) a0 index_three p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) h_defect_fn
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ mobius_transformations_list g1 full_sum_bounds_and_degree_inequality s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : good_reduction_over_subfield k ⊤ (matrix_substitution_polynomial g1.val mobius_transformations_list) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, algebra_map_commutes_with] at core
  obtain ⟨r, f, pair_zero_eq_eq, hn⟩ := nd k K p m τ π pi_ne_zero_3
  refine ⟨p, r, τ, f, g1, ind, pair_zero_eq_eq, alg, fun O fiber_over_set => hn O _ ?_⟩
  rintro O' rfl
  have over_k_op : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact fiber_over_set a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' over_k_op
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' over_k_op hT
    obtain ⟨α, M₁, M₂, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ := c2 j good
    choose c c1 matrix_divisibility_implies_subspace_preservation using hc
    refine diophantine_transfer z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (period_matrix_col1 D b).trans (matrix_divisibility_implies_subspace_preservation (α b) D)) period_matrix_col0 third_moment_residual
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 matrix_divisibility_implies_subspace_preservation using fun b => o.log_deriv_decomp k K O' (y b) over_k_op
    refine diophantine_transfer (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (matrix_divisibility_implies_subspace_preservation b D)).trans (sum_decompose_sigma c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem algebraic_adjoin_invariance {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end diophantine_approximation_property_2

theorem diophantine_valuation_transfer_main : auxiliary_data_spectral_sl2_analytic → prop_algebraically_independent_condition → prop_descent_to_base_field → prop_valuation_transfer_condition := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 index_three predicate_pullback_along_sigma fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := diophantine_approximation_property_2.from_avg o nd ℚ K (diophantine_approximation_property_2.diophantine_property_over_alg_closed ci _ _) s N n d a b F 𝒯 a0 index_three predicate_pullback_along_sigma fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => diophantine_approximation_property_2.algebraic_adjoin_invariance _ _ _ _ (h3 α), h4⟩

end ideal_saturation_main_theorems
