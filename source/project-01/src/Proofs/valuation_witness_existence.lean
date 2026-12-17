import Proofs.irreducibility_framework
import Proofs.field_descent_valuation
import Proofs.derivation_extension_valuation
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence derivation_frame_existence.matrix_lift_to_mv_polynomial Matrix

namespace ideal_saturation_main_theorems

namespace derivation_extension_valuation

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), one_2 τ₀ i * rel_prod_x π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, algebra_map_commutes_with, funext hτ, rel_prod_x, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem from_avg (o : auxiliary_data_spectral_sl2_analytic) (co : prop_abstract_diophantine_condition) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic E] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic L]
    [Algebra E L] [IsScalarTower algebraic_closure_Q_galois_stabilizer_arithmetic E L] [Finite J] (τ : Fin p → L) (F : approximate_eigen_valuation r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : approximate_eigen_valuation r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (forall_measurable : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic τ)
    (sum_is_type_fn : good_polynomial_structure_ideal_saturation_main_theorems n' d a₀ b₀ F) (jet_galois_equivariance_local : ∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over algebraic_closure_Q_galois_stabilizer_arithmetic O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, ramification_condition_ramification_uniformization (n - (n' + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ (α : Fin p → tree_node_tree_pullback_submodule r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic L L) b, ∑ a, M b a * D (τ a) = D ((matrix_substitution_polynomial (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O := by
  have fourier_transform_sum_a_identity := o.derivation_axioms_2
  have pointwise_subset_of_family_eq := o.matrix_substitution_polynomial
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  obtain ⟨e⟩ := o.nullstellensatz_exists r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (fourier_transform_sum_a_identity algebraic_closure_Q_galois_stabilizer_arithmetic L).2.2 E
  have kill : ∀ D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have alg_indep_tau : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom algebraic_closure_Q_galois_stabilizer_arithmetic E L) (by
    have : (IsScalarTower.toAlgHom algebraic_closure_Q_galois_stabilizer_arithmetic E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis algebraic_closure_Q_galois_stabilizer_arithmetic τ₀ := algebraic_independence_to_transcendence_basis alg_indep_tau fun y => ((fourier_transform_sum_a_identity algebraic_closure_Q_galois_stabilizer_arithmetic E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity algebraic_closure_Q_galois_stabilizer_arithmetic E).2.1 p τ₀ alg_indep_tau
  have h_c_p : good_polynomial_structure_ideal_saturation_main_theorems n' d a₀ b₀ F₀ := ((o.h_invariance_props r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : approximate_eigen_valuation r n E => (pointwise_subset_of_family_eq r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : approximate_eigen_valuation r n E), support_bounded_by_degree_ideal_saturation_main_theorems d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (coefficient_extraction_ring_hom (map (algebraMap E L) P) (e.φ l)) = 1) → ramification_condition_ramification_uniformization (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_unit_preservation O _ _ hl
  have derivation_zero_iff : ∀ (D : Derivation algebraic_closure_Q_galois_stabilizer_arithmetic E E) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F₀ = matrix_differential_operator_ideal_saturation_main_theorems Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivation_coefficient_map_ideal_saturation_main_theorems D' F = map (algebraMap E L) (derivation_coefficient_map_ideal_saturation_main_theorems D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((pointwise_subset_of_family_eq r n L F).2.2.2.2.2.2.2.2.2 algebraic_closure_Q_galois_stabilizer_arithmetic D').1, coeff_map, ((pointwise_subset_of_family_eq r n E F₀).2.2.2.2.2.2.2.2.2 algebraic_closure_Q_galois_stabilizer_arithmetic D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, jet_galois_equivariance_local D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ h_c_p derivation_zero_iff J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have h_exists_16 : Over algebraic_closure_Q_galois_stabilizer_arithmetic (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', term_one_x, total_scale⟩, H2⟩ := H _ h_exists_16
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ term_one_x total_scale).1, fun D b => ?_, (push _ O hτ term_one_x total_scale).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (matrix_substitution_polynomial (h₀ j).val F₀) = matrix_substitution_polynomial (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((pointwise_subset_of_family_eq r n L F).2.2.2.1 d sum_is_type_fn.additive_map_vanishes_on_closure).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', term_one_x, total_scale⟩ := H2 j (down O _ (((pointwise_subset_of_family_eq r n E F₀).2.2.2.1 d h_c_p.additive_map_vanishes_on_closure).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ term_one_x total_scale).1, fun D b => ?_, (push _ O hτ term_one_x total_scale).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end derivation_extension_valuation

theorem main_theorem_implication_ideal_saturation_main_theorems_3 : auxiliary_data_spectral_sl2_analytic → prop_abstract_diophantine_condition → prop_algebraically_independent_condition := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp forall_measurable sum_is_type_fn jet_galois_equivariance_local gen
  obtain ⟨_⟩ := derivation_extension_valuation.pair_shift L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := field_descent_valuation.descent_to_intermediate_field (k := algebraic_closure_Q_galois_stabilizer_arithmetic) τ F h
  obtain ⟨m, π, pi_ne_zero_3, H⟩ := derivation_extension_valuation.from_avg o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (derivation_extension_valuation.is_unit_of_is_unit_submodule algebraic_closure_Q_galois_stabilizer_arithmetic forall_measurable) sum_is_type_fn
    (fun D Y e a => by
      obtain ⟨D', q⟩ := derivation_extension_valuation.alg_indep_elim algebraic_closure_Q_galois_stabilizer_arithmetic D
      exact (q _).symm.trans (jet_galois_equivariance_local D' Y (Eq.trans (by simp only [derivation_coefficient_map_ideal_saturation_main_theorems, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := derivation_extension_valuation.alg_indep_elim algebraic_closure_Q_galois_stabilizer_arithmetic D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.matrix_substitution_polynomial r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, pi_ne_zero_3, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', term_one_x, total_scale, power_p_minus_one_in_closure⟩, H2⟩ := H O (derivation_extension_valuation.lift_to_over_mk algebraic_closure_Q_galois_stabilizer_arithmetic hO)
  refine ⟨⟨z, M, M', term_one_x, fun D b => ?_, power_p_minus_one_in_closure⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := derivation_extension_valuation.up algebraic_closure_Q_galois_stabilizer_arithmetic o.derivation_axioms_2 D
    simpa only [q] using total_scale D' b
  · obtain ⟨α, M, M', term_one_x, total_scale, power_p_minus_one_in_closure⟩ := H2 j hj
    refine ⟨α, M, M', term_one_x, fun D b => ?_, power_p_minus_one_in_closure⟩
    obtain ⟨D', q⟩ := derivation_extension_valuation.up algebraic_closure_Q_galois_stabilizer_arithmetic o.derivation_axioms_2 D
    simpa only [q] using total_scale D' b

end ideal_saturation_main_theorems
