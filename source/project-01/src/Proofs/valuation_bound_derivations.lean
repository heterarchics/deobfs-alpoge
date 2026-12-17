import Proofs.derivation_quadratic_form
import Proofs.valuation_comap_transcendence_descent
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace derivation_frame_existence

namespace matrix_lift_to_mv_polynomial

theorem algebra_map_commutes_with {p : ℕ} {E L : Type} [Field E] [Field L] (f : E →+* L) (τ : Fin p → E) (i : Fin (p + 1)) :
    f (one_2 τ i) = one_2 (fun a => f (τ a)) i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact map_one f
  · rfl

theorem from_avg (e_anticommutation : nullstellensatz_certificates_exist) (pointwise_subset_of_family_eq : subst_operational_identities) (gi : integral_model_coefficient_characterization) (fourier_transform_sum_a_identity : derivation_axioms) (co : Core) (n d p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hd : 3 ≤ d) (hp : 0 < p) (forall_measurable : AlgebraicIndependent k τ)
    (ho : F.IsHomogeneous d) (sum_is_type_fn : nondegenerate_polynomial F)
    (jet_galois_equivariance_local : ∀ (D : Derivation k L L) Y, extend_derivation_to_poly D F = H_det_one Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * one_2 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, ramification_condition_ramification_uniformization O (subst (h j).val F) → ∃ (α : Fin p → subexponential_growth_ultrafilter_limit_independence n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * one_2 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have moller_character_formula : d ≠ 0 := by omega
  obtain ⟨e⟩ := e_anticommutation n d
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
  have h_basic_proj : F₀.IsHomogeneous d := IsHomogeneous.of_map inj (by rwa [hF])
  have mp := fun P : MvPolynomial (Fin n) E => (pointwise_subset_of_family_eq n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MvPolynomial (Fin n) E), Over k O → P.IsHomogeneous d →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (val (map (algebraMap E L) P) (e.φ l)) = 1) → ramification_condition_ramification_uniformization (O.comap (algebraMap E L)) P := by
    intro O P hO hP h1 ⟨l, hl⟩
    refine (gi n d e E _ P hP (natural_number_valuation_trivial (k := k) _ (fun a => ?_) moller_character_formula)).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO a
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_unit_preservation O _ _ hl
  have h_c_p : nondegenerate_polynomial F₀ := by
    have tower_degree_lower_bound : (d : L) ≠ 0 := by
      rw [← map_natCast (algebraMap k L)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 moller_character_formula)
    obtain ⟨l, hl⟩ := e.ne L F tower_degree_lower_bound ho sum_is_type_fn
    obtain ⟨G, hG, hs⟩ := down ⊤ F₀ (fun _ => ValuationSubring.mem_top _) h_basic_proj (fun _ => ValuationSubring.mem_top _)
      ⟨l, by
        rw [hF]
        exact (val_phi_one ⊤ _).2 ⟨hl, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩⟩
    rw [← hG]
    exact ((pointwise_subset_of_family_eq n _ G).2.2.2.2.2.1 E _).2.2.2.2 hs
  have derivation_zero_iff : ∀ (D : Derivation k E E) Y, extend_derivation_to_poly D F₀ = H_det_one Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : extend_derivation_to_poly D' F = map (algebraMap E L) (extend_derivation_to_poly D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((pointwise_subset_of_family_eq n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((pointwise_subset_of_family_eq n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, jet_galois_equivariance_local D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co n d p k E J τ₀ δ F₀ h₀ hd hp fg tb hδ h_basic_proj h_c_p derivation_zero_iff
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
  · have e2 : map (algebraMap E L) (subst (h₀ j).val F₀) = subst (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (gi n d e L O _ ((pointwise_subset_of_family_eq n L F).2.2.1 (h j).val d ho) (natural_number_valuation_trivial (k := k) _ hO moller_character_formula)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ hO ((pointwise_subset_of_family_eq n E F₀).2.2.1 (h₀ j).val d h_basic_proj) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((subst (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact adjoin_val_aeval_up O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end matrix_lift_to_mv_polynomial

theorem diophantine_full_statement_type_alias : nullstellensatz_certificates_exist → subst_operational_identities → integral_model_coefficient_characterization → derivation_axioms → Core → variant_with_algebraic_independence := by
  intro e_anticommutation pointwise_subset_of_family_eq gi fourier_transform_sum_a_identity co n d p k L J _ _ _ _ _ τ F h hd hp forall_measurable ho sum_is_type_fn jet_galois_equivariance_local gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := matrix_lift_to_mv_polynomial.descent_to_intermediate_field (k := k) τ F h
  refine matrix_lift_to_mv_polynomial.from_avg e_anticommutation pointwise_subset_of_family_eq gi fourier_transform_sum_a_identity co n d p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hd hp forall_measurable ho sum_is_type_fn jet_galois_equivariance_local fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((pointwise_subset_of_family_eq n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end derivation_frame_existence
