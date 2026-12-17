module
public import Proofs.kahler_differential_integrality

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

def derivation_valuation_condition_gaussian_theta_transformations {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def main_derivation_bound_statement : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def derivation_bound_implies_integrality : Prop :=
  main_derivation_bound_statement → derivation_integrality_bound

def tower_extension_existence_gaussian_theta_transformations : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (h_val_subring_3 : ValuationSubring N) (congruence_lift_existence : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      h_val_subring_3.comap (algebraMap K' N) = O ∧
      (∀ z : K', congruence_lift_existence (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, congruence_lift_existence y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap E N)) ∧
          HenselianLocalRing (h_val_subring_3.comap (algebraMap E N))

def derivation_condition_coprime_step : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_gaussian_theta_transformations O D F ((l : K) ^ c) → derivation_valuation_condition_gaussian_theta_transformations O D M ((l : K) ^ c)

def derivation_condition_degree_l_step : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_gaussian_theta_transformations O D F ((l : K) ^ c) → derivation_valuation_condition_gaussian_theta_transformations O D M ((l : K) ^ (c + 1))

def full_derivation_bound_hypotheses : Prop :=
  derivation_bound_implies_integrality → tower_extension_existence_gaussian_theta_transformations →
    derivation_condition_coprime_step → derivation_condition_degree_l_step → derivation_integrality_bound

private theorem derive_main_bound_from_tower
    (hT : tower_extension_existence_gaussian_theta_transformations) (hm : derivation_condition_coprime_step)
    (hw : derivation_condition_degree_l_step) : main_derivation_bound_statement := by
  intro L' K' _ _ _ _ δ l hl F O h_discrete_val_ring henselian_ring hfin hδ h_param_19 h_inv_not_mem D hDF nonvanishing_log_representation x hx
  obtain ⟨N, _, _, _, _, h_val_subring_3, congruence_lift_existence, T, k, M, h_witness_3, hDN, h_obtain_6, obtain_result_5, omega1_relation, term_wtgbgz, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O h_discrete_val_ring henselian_ring hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ h_val_subring_3 ↔ z ∈ O := by
    intro z; rw [← h_witness_3]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have h_mem_cast : (l : N) ∈ h_val_subring_3 := hcast ▸ (hmem _).2 h_param_19
  have l_inv_not_in_set : (l : N)⁻¹ ∉ h_val_subring_3 := by
    rw [← hcast, ← map_inv₀, hmem]; exact h_inv_not_mem
  have hbase : derivation_valuation_condition_gaussian_theta_transformations h_val_subring_3 congruence_lift_existence (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have norm_nonneg_z : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact nonvanishing_log_representation z hz norm_nonneg_z
  have hF := hE _ le_rfl
  have h_cong_lift := hm L' N l 0 hl _ T h_val_subring_3 h_obtain_6 hF.1 hF.2 obtain_result_5 h_mem_cast l_inv_not_in_set congruence_lift_existence (hDE _ le_rfl) (hDE T h_obtain_6)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      derivation_valuation_condition_gaussian_theta_transformations h_val_subring_3 congruence_lift_existence (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [omega1_relation]; exact ⟨h_obtain_6, h_cong_lift⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := ih (by omega)
      obtain ⟨m_le_m_sq, hrank⟩ := term_wtgbgz i (by omega)
      have he_applied := hE _ hle
      exact ⟨hle.trans m_le_m_sq, hw L' N l i hl (M i) (M (i + 1)) h_val_subring_3 m_le_m_sq he_applied.1 he_applied.2 hrank h_mem_cast l_inv_not_in_set
        congruence_lift_existence (hDE _ hle) (hDE _ (hle.trans m_le_m_sq)) homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have h_k_le_card : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel h_k_le_card, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem h_param_19 _) htop

theorem full_derivation_bound_proved : full_derivation_bound_hypotheses :=
  fun h_main_bound_3 hT hm hw => h_main_bound_3 (derive_main_bound_from_tower hT hm hw)

def dvr_henselian_extension_propagation : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_val_subring_3 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap F N)) →
    HenselianLocalRing (h_val_subring_3.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap E N)) ∧
        HenselianLocalRing (h_val_subring_3.comap (algebraMap E N))

def tower_from_dvr_propagation : Prop :=
  dvr_henselian_extension_propagation → tower_extension_existence_gaussian_theta_transformations

def derivation_extension_with_discrete_valuation : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def derivation_ext_implies_main : Prop :=
  derivation_extension_with_discrete_valuation → derivation_bound_implies_integrality

def discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_2 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_val_subring_3 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap E N))

def henselian_preserved_by_intermediate_extension : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (h_val_subring_3 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (h_val_subring_3.comap (algebraMap F N)) →
    HenselianLocalRing (h_val_subring_3.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (h_val_subring_3.comap (algebraMap E N))

theorem discrete_and_henselian_implication (hD : discrete_valuation_preserved_by_intermediate_extension_gaussian_theta_transformations_2)
    (hH : henselian_preserved_by_intermediate_extension) : dvr_henselian_extension_propagation :=
  fun L' N _ _ _ _ F h_val_subring_3 hfin h_discrete_val_ring henselian_ring E hE =>
    ⟨hD L' N F h_val_subring_3 hfin h_discrete_val_ring E hE, hH L' N F h_val_subring_3 hfin h_discrete_val_ring henselian_ring E hE⟩

def valuation_uniqueness_over_algebraic_extension : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def valuation_uniqueness_implies_henselian_preservation : Prop :=
  valuation_uniqueness_over_algebraic_extension → henselian_preserved_by_intermediate_extension

def derivation_extension_with_discrete_and_henselian : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (matrix_polynomial_growth_bounded_type_annihilators : ValuationSubring M) (E : IntermediateField L' M)
      (h_triple_4 : Derivation L' E E),
      matrix_polynomial_growth_bounded_type_annihilators.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((h_triple_4 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (matrix_polynomial_growth_bounded_type_annihilators.comap (algebraMap E M)) ∧
      HenselianLocalRing (matrix_polynomial_growth_bounded_type_annihilators.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * h_triple_4 y : E) : M) ∈ matrix_polynomial_growth_bounded_type_annihilators

def strong_derivation_ext_implies_weak_gaussian_theta_transformations_2 : Prop := derivation_extension_with_discrete_and_henselian → derivation_extension_with_discrete_valuation

def valuation_contradiction_for_unit_root_gaussian_theta_transformations_3 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def contradiction_implies_uniqueness : Prop :=
  valuation_contradiction_for_unit_root_gaussian_theta_transformations_3 → valuation_uniqueness_over_algebraic_extension

end bounded_height_framework.gaussian_theta_transformations
