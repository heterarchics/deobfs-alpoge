import Proofs.equiv_polynomial_axioms
import Proofs.mv_poly_subst_adjoin

noncomputable section

open MvPolynomial IntermediateField derivation_frame_existence derivation_frame_existence.primcodable_structure
open Filter hiding map

namespace ideal_saturation_main_theorems.E

namespace field_existence_and_approximation
open derivation_frame_existence.primcodable_structure.mv_poly_subst_adjoin

theorem alg_indep_elim (o : auxiliary_data_spectral_sl2_analytic) (gi : complex_equivalence_condition) (log2_color_count : valuation_ring_transfer_property) (D : enriched_data) (h : ∀ e, approximation_sequence D.n D.d D.a D.b e D.G)
    (c : coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G)) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra K ℂ) (z : Fin D.T → K) (F : approximate_eigen_valuation D.s D.N K),
      D.y = algebraMap K ℂ ∘ z ∧ adjoin ℚ (Set.range z) = ⊤ ∧ matrix_determinant_polynomial_ideal_saturation_main_theorems D.G = map (algebraMap K ℂ) F ∧ good_polynomial_structure_ideal_saturation_main_theorems D.n D.d D.a D.b F ∧
        ∀ O : ValuationSubring K, Set.range z ⊆ O → generic_integral_reduction (D.N - (D.n + 1)) D.d O F := by
  obtain ⟨K, _, _, _, z, e, top⟩ := derivation_frame_existence.primcodable_structure.mv_poly_subst_adjoin.gen D.y
  have sub : ∀ O : ValuationSubring K, Set.range z ⊆ O → zero_adjoined_range D.y ⊆ algebraMap K ℂ '' O := fun O l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, O.zero_mem, map_zero _⟩, ⟨z i, l ⟨i, rfl⟩, (congrFun e i).symm⟩]
  obtain ⟨F, hF⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ) (x := matrix_determinant_polynomial_ideal_saturation_main_theorems D.G)).2 fun a m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact Set.image_subset_range _ _ (sub ⊤ (fun _ _ => ValuationSubring.mem_top _) (c.1 α))
  have g := (gi _ _ _ _ _ _ D.G (h 0).2.1).2 h
  rw [← hF] at g c
  replace g := ((o.h_invariance_props _ _ _ _ _ _ K F).2 ℂ _).1 g
  exact ⟨K, _, ‹_›, _, z, F, e, top, hF.symm, g, fun O l =>
    ⟨F, 1, (log2_color_count _ _ _ _ _ K ℂ _ F g.additive_map_vanishes_on_closure).2 O _ (sub O l) c, (o.matrix_substitution_polynomial _ _ _ _).1.symm⟩⟩

theorem existence_of_bilinear_forms (o : auxiliary_data_spectral_sl2_analytic) (sz : conditions) {s N p : ℕ} {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ] [Fintype ι] {z : ι → K}
    (top : adjoin ℚ (Set.range z) = ⊤) {F : approximate_eigen_valuation s N K} {τ : Fin p → K} {g : GL (Fin N) (AlgebraicClosure K)}
    {_ : Algebra ℚ (AlgebraicClosure K)} (ga : ∀ α, IsAlgebraic (adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) :
    ∀ᶠ b in atTop, row_op_closed_property b (map (algebraMap K ℂ) F) (algebraMap K ℂ ∘ z) (algebraMap K ℂ ∘ τ) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ :=
    ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e : matrix_substitution_polynomial (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (matrix_substitution_polynomial g.val (map (algebraMap K _) F)) := by
    rw [((o.matrix_substitution_polynomial _ _ _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((sz _ ℂ (algebraMap K ℂ ∘ z) _).2 (adjoin_algebraic_of_algebraically_independent (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ mem_2 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (fin _)).2 (Set.forall_mem_range
    (p := fun c => ∀ᶠ b in atTop, polynomial_data_structure b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
      ((sz _ ℂ (algebraMap K ℂ ∘ τ) _).2 (adjoin_algebraic_of_algebraically_independent ψ (fun a => hψ ▸ mem_2 ψ a.2) (ga α))).1)
  filter_upwards [a1, a2] with b u v
  exact ⟨g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e, coeff_map]; exact v _ ⟨α, rfl⟩⟩

end field_existence_and_approximation

theorem main_implication_chain_full_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → complex_equivalence_condition → valuation_ring_transfer_property → base_hypotheses_conjunction → distance_completeness case_a_positive_b_zero_interpolation := by
  intro o e gi log2_color_count ⟨hm, cl, fib, fourier_coefficient⟩ D
  by_cases h : ∀ e, approximation_sequence D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ D.b = 0) ∧ coefficient_set_matrix_factorization (zero_adjoined_range D.y) (D.N - (D.n + 1)) D.e (matrix_determinant_polynomial_ideal_saturation_main_theorems D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, eval_mv_poly_map, top, lift_upper_half_plane, holds_commutation_under_algebra_map, mod⟩ := field_existence_and_approximation.alg_indep_elim o gi log2_color_count D h c.2
  rw [c.1.2] at holds_commutation_under_algebra_map
  obtain ⟨c', θ, membership_predicate_from_set_family, tor⟩ := hm D.a c.1.1 D.N D.n D.d (index_data_structure D.s D.N D.d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, forall_measurable, pair_zero_eq_eq, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 membership_predicate_from_set_family ℚ K F {Set.range z} ((hC K F).2 holds_commutation_under_algebra_map) (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fourier_coefficient _ K p m z τ f top forall_measurable pair_zero_eq_eq fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (field_existence_and_approximation.existence_of_bilinear_forms o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [eval_mv_poly_map, lift_upper_half_plane]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

end ideal_saturation_main_theorems.E
