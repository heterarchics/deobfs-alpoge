import Proofs.diophantine_axiom_framework
import Proofs.valuation_bound_derivations
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence derivation_frame_existence.matrix_lift_to_mv_polynomial

namespace ideal_saturation_main_theorems

namespace field_descent_valuation

theorem descent_to_intermediate_field {n p : ℕ} {σ k L J : Type} [Field k] [Field L] [Algebra k L] [Finite J] (τ : Fin p → L)
    (F : MvPolynomial σ L) (h : J → GL (Fin n) L) : ∃ (E : IntermediateField k L) (τ₀ : Fin p → E)
      (F₀ : MvPolynomial σ E) (h₀ : J → GL (Fin n) E), (∀ a, algebraMap E L (τ₀ a) = τ a) ∧
      map (algebraMap E L) F₀ = F ∧ (∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val) ∧
      (⊤ : IntermediateField k E).FG ∧ ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → (∀ α, D (F.coeff α) = 0) →
        (∀ j i i', D ((h j).val i i') = 0) → ∀ y : E, D (algebraMap E L y) = 0 := by
  classical
  let S : Set L := (Set.range τ ∪ (fun α => F.coeff α) '' F.support) ∪
    Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2
  have hS : S.Finite := ((Set.finite_range _).union (F.support.finite_toSet.image _)).union (Set.finite_range _)
  have sub := IntermediateField.subset_adjoin k S
  have m1 : ∀ α, F.coeff α ∈ IntermediateField.adjoin k S := fun α => by
    by_cases hα : α ∈ F.support
    · exact sub (Or.inl (Or.inr ⟨α, hα, rfl⟩))
    · rw [notMem_support_iff.1 hα]
      exact zero_mem _
  let M : J → Matrix (Fin n) (Fin n) (IntermediateField.adjoin k S) := fun j =>
    Matrix.of fun i i' => ⟨(h j).val i i', sub (Or.inr ⟨(j, i, i'), rfl⟩)⟩
  have hM : ∀ j, (M j).map (algebraMap _ L) = (h j).val := fun j => by
    ext i i'
    rfl
  have det_bound_divisibility : ∀ j, (M j).det ≠ 0 := fun j h0 => by
    have := RingHom.map_det (algebraMap _ L) (M j)
    rw [h0, map_zero, RingHom.mapMatrix_apply, hM] at this
    exact (Matrix.isUnits_det_units (h j)).ne_zero this.symm
  refine ⟨IntermediateField.adjoin k S, fun a => ⟨τ a, sub (Or.inl (Or.inl ⟨a, rfl⟩))⟩,
    ∑ α ∈ F.support, monomial α ⟨F.coeff α, m1 α⟩, fun j => Matrix.GeneralLinearGroup.mkOfDetNeZero (M j) (det_bound_divisibility j),
    fun _ => rfl, ?_, hM, ?_, fun D h1 h2 h3 y => derivation_vanishing_on_adjoin_valuation_comap_transcendence_descent S D ?_ y y.2⟩
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_monomial]
    rfl
  · exact IntermediateField.fg_top_iff.2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hS))
  · rintro s ((⟨a, rfl⟩ | ⟨α, _, rfl⟩) | ⟨x, rfl⟩)
    · exact h1 a
    · exact h2 α
    · exact h3 _ _ _

theorem from_avg (e_anticommutation : nullstellensatz_certificates_exist) (pointwise_subset_of_family_eq : polynomial_action_properties) (fourier_transform_sum_a_identity : derivation_axioms) (co : Core) (r n n' d a₀ b₀ : ℕ) (c : ℝ)
    (θ : V_sum n (index_data_structure r n d)) (𝒞 : combinatorial_data_structure r n n' d a₀ b₀ θ) (im : admissible_form_structure n' d a₀ b₀ c θ) (p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : approximate_eigen_valuation r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : approximate_eigen_valuation r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hp : 0 < p) (forall_measurable : AlgebraicIndependent k τ)
    (sum_is_type_fn : 𝒞.P L F)
    (jet_galois_equivariance_local : ∀ (D : Derivation k L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * one_2 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, ramification_condition_ramification_uniformization (n - (n' + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ (α : Fin p → tree_node_tree_pullback_submodule r n →₀ ℕ) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * one_2 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((matrix_substitution_polynomial (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨e⟩ := e_anticommutation r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (fourier_transform_sum_a_identity k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have alg_indep_tau : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := algebraic_independence_to_transcendence_basis alg_indep_tau fun y => ((fourier_transform_sum_a_identity k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (fourier_transform_sum_a_identity k E).2.1 p τ₀ alg_indep_tau
  have h_c_p : 𝒞.P E F₀ := (𝒞.field E L (algebraMap E L) F₀).1 (by rwa [hF])
  have ho := (𝒞.basic L F sum_is_type_fn).1
  have h_basic_proj := (𝒞.basic E F₀ h_c_p).1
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
  have derivation_zero_iff : ∀ (D : Derivation k E E) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F₀ = matrix_differential_operator_ideal_saturation_main_theorems Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivation_coefficient_map_ideal_saturation_main_theorems D' F = map (algebraMap E L) (derivation_coefficient_map_ideal_saturation_main_theorems D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((pointwise_subset_of_family_eq r n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((pointwise_subset_of_family_eq r n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, jet_galois_equivariance_local D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co r n n' d a₀ b₀ c θ 𝒞 im p k E J τ₀ δ F₀ h₀ hp fg tb hδ h_c_p derivation_zero_iff
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have h_exists_16 : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ h_exists_16 i
  have e1 : algebraMap E L (s * one_2 τ₀ i) = algebraMap E L s * one_2 τ i := by
    rw [map_mul, algebra_map_commutes_with, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact adjoin_val_aeval_up O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (matrix_substitution_polynomial (h₀ j).val F₀) = matrix_substitution_polynomial (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((pointwise_subset_of_family_eq r n L F).2.2.2.1 d ho).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ (((pointwise_subset_of_family_eq r n E F₀).2.2.2.1 d h_basic_proj).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((matrix_substitution_polynomial (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact adjoin_val_aeval_up O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end field_descent_valuation

theorem diophantine_full_statement_type_alias : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist → derivation_frame_existence.derivation_axioms → Core → variant_with_algebraic_independence := by
  intro full_closure_structure_instance e_anticommutation fourier_transform_sum_a_identity co r n n' d a₀ b₀ c θ 𝒞 im p k L J _ _ _ _ _ τ F h hp forall_measurable sum_is_type_fn jet_galois_equivariance_local gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := field_descent_valuation.descent_to_intermediate_field (k := k) τ F h
  refine field_descent_valuation.from_avg e_anticommutation full_closure_structure_instance.matrix_substitution_polynomial fourier_transform_sum_a_identity co r n n' d a₀ b₀ c θ 𝒞 im p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hp forall_measurable sum_is_type_fn jet_galois_equivariance_local fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((full_closure_structure_instance.matrix_substitution_polynomial r n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end ideal_saturation_main_theorems
