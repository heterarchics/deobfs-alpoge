import Proofs.diophantine_axiom_framework

noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems.symmetry_condition

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (column_degree_d_exponent_finset s N d) ℤ

def card_product_bound_T {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def universal_polynomial (s N d : ℕ) : approximate_eigen_valuation s N (U s N d) := reconstruct_from_coefficients_ideal_saturation_main_theorems (d := d) (X : column_degree_d_exponent_finset s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := index_data_structure s N d ⊕ ((Fin c → index_data_structure s N d) × (Fin c → Fin N))

def exists_renaming_subgroup {A : Type} [CommRing A] (c d : ℕ) (F : approximate_eigen_valuation s N A) : J s N c d → exponential_map_posdef N A :=
  Sum.elim (logHeight_sum_bound d F) fun p : (Fin c → index_data_structure s N d) × (Fin c → Fin N) => det_update_col_def (logHeight_sum_bound d F) p.1 p.2

theorem map_commutes_with_construction_universal_polynomial_resultant_and_growth_bounds {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : column_degree_d_exponent_finset s N d → A) :
    map f (reconstruct_from_coefficients_ideal_saturation_main_theorems x) = reconstruct_from_coefficients_ideal_saturation_main_theorems (f ∘ x) := by
  simp only [reconstruct_from_coefficients_ideal_saturation_main_theorems, map_sum, map_monomial, Function.comp]

theorem eval_universal_poly_at_X {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) (α : column_degree_d_exponent_finset s N d) : card_product_bound_T F (X α) = F.coeff α.1 := by
  simp [card_product_bound_T]

theorem map_commutes_with_resultant {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : approximate_eigen_valuation s N A) :
    card_product_bound_T (d := d) (map f F) = f.comp (card_product_bound_T F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [card_product_bound_T, coeff_map]

theorem map_of_resultant_is_identity (k : diophantine_full_statement_extends_hypotheses) {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) (hF : support_bounded_by_degree_ideal_saturation_main_theorems d F) :
    map (card_product_bound_T F) (universal_polynomial s N d) = F := by
  rw [universal_polynomial, map_commutes_with_construction_universal_polynomial_resultant_and_growth_bounds]
  have : (card_product_bound_T (d := d) F) ∘ (X : column_degree_d_exponent_finset s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => eval_universal_poly_at_X F α
  rw [this]
  exact ((k.matrix_substitution_polynomial s N A F).2.2.2.1 d hF).2.2.2

theorem canonical_matrix_satisfies_condition (k : diophantine_full_statement_extends_hypotheses) : support_bounded_by_degree_ideal_saturation_main_theorems d (universal_polynomial s N d) :=
  ((k.matrix_substitution_polynomial s N (U s N d) 0).2.2.2.2.1 d (X : column_degree_d_exponent_finset s N d → U s N d)).1

theorem gen_commutes_with_ring_map (k : diophantine_full_statement_extends_hypotheses) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : approximate_eigen_valuation s N A)
    (β : index_data_structure s N d) : logHeight_sum_bound d (map f F) β = map f (logHeight_sum_bound d F β) := by
  obtain ⟨e, -, he⟩ := (k.logHeight_sum_bound s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem map_commutes_with_universal_polynomial_resultant_and_growth_bounds (k : diophantine_full_statement_extends_hypotheses) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : approximate_eigen_valuation s N A) :
    span_2 f (exists_renaming_subgroup c d F) = exists_renaming_subgroup c d (map f F) := by
  have ht : logHeight_sum_bound d (map f F) = span_2 f (logHeight_sum_bound d F) := funext fun β => gen_commutes_with_ring_map k f F β
  funext j
  rcases j with β | p
  · exact (gen_commutes_with_ring_map k f F β).symm
  · show map f (det_update_col_def (logHeight_sum_bound d F) p.1 p.2) = det_update_col_def (logHeight_sum_bound d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (index_data_structure s N d) (logHeight_sum_bound d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem flatten_coeff_extracted (k : diophantine_full_statement_extends_hypotheses) {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) (hF : support_bounded_by_degree_ideal_saturation_main_theorems d F) :
    exists_renaming_subgroup c d F = span_2 (card_product_bound_T F) (exists_renaming_subgroup c d (universal_polynomial s N d)) := by
  rw [map_commutes_with_universal_polynomial_resultant_and_growth_bounds k, map_of_resultant_is_identity k F hF]

theorem gen_iff_conjunction (k : diophantine_full_statement_extends_hypotheses) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : approximate_eigen_valuation s N A) (x : Fin N → K) :
    is_pull_family (gen (exists_renaming_subgroup c d F)) φ x ↔ is_pull_family (gen (logHeight_sum_bound d F)) φ x ∧ ∀ (ι : Fin c → index_data_structure s N d) (κ : Fin c → Fin N), eval₂ φ x (det_update_col_def (logHeight_sum_bound d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (exists_renaming_subgroup c d F)).1 K φ x).1, ((k.gen N A (index_data_structure s N d) (logHeight_sum_bound d F)).1 K φ x).1]
  simp only [exists_renaming_subgroup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem common_zero_iff (k : diophantine_full_statement_extends_hypotheses) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : approximate_eigen_valuation s N A) (hF : support_bounded_by_degree_ideal_saturation_main_theorems d F)
    (x : Fin N → K) : is_pull_family (gen (exists_renaming_subgroup c d (universal_polynomial s N d))) (φ.comp (card_product_bound_T F)) x ↔ is_pull_family (gen (exists_renaming_subgroup c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (exists_renaming_subgroup c d (universal_polynomial s N d))).1 K (φ.comp (card_product_bound_T F)) x).1,
    ((k.gen N A (J s N c d) (exists_renaming_subgroup c d F)).1 K φ x).1, flatten_coeff_extracted k F hF]
  simp only [span_2, eval₂_map]

theorem resultant_preserves_determinant (k : diophantine_full_statement_extends_hypotheses) {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) (hF : support_bounded_by_degree_ideal_saturation_main_theorems d F)
    (I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ) : card_product_bound_T F (jacobian_coefficient_matrix I (universal_polynomial s N d)).det = (jacobian_coefficient_matrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.matrix_substitution_polynomial s N (U s N d) (universal_polynomial s N d)).2.2.2.2.2.1 A (card_product_bound_T F)).2.2.1 I, map_of_resultant_is_identity k F hF]

theorem rename_subtypes_val_equals_resultant {A : Type} [CommRing A] (F : approximate_eigen_valuation s N A) (w : U s N d) :
    coefficient_extraction_ring_hom F (rename Subtype.val w) = card_product_bound_T F w := by
  simp only [coefficient_extraction_ring_hom, card_product_bound_T, coe_eval₂Hom, eval₂_rename]
  rfl

def specialized_unit_set (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : exponential_map_posdef N (U s N d)) * X l ^ e ∈ gen (exists_renaming_subgroup c d (universal_polynomial s N d))}

theorem specialized_unit_set_iff {u : U s N d} : u ∈ specialized_unit_set s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : exponential_map_posdef N (U s N d)) * X l ^ e ∈ gen (exists_renaming_subgroup c d (universal_polynomial s N d)) := Iff.rfl

def rational_submodule (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (jacobian_coefficient_matrix I (universal_polynomial s N d)).det = u}

theorem determinant_image_set_iff {u : U s N d} : u ∈ rational_submodule s N d ↔ ∃ I, (jacobian_coefficient_matrix I (universal_polynomial s N d)).det = u := Iff.rfl

theorem ideal_span_finite_subset (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem matrix_selector {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev height_data_structure_ultrafilter_limit_independence (domain_equiv_transfer character_type : Finset (U s N d)) : Type := {x // x ∈ domain_equiv_transfer} × {x // x ∈ character_type}

def polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds (s N : ℕ) (f : approximate_eigen_valuation s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : approximate_eigen_valuation s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.add {f g : approximate_eigen_valuation s N ℂ → (Fin N → ℂ) → ℂ} (hf : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N f) (hg : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N g) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono hR hC le_rfl (Nat.le_add_right _ _)) (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mul {f g : approximate_eigen_valuation s N ℂ → (Fin N → ℂ) → ℂ} (hf : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N f) (hg : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N g) :
    polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const (a : ℂ) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.coeff (α : tree_node_tree_pullback_submodule s N →₀ ℕ) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.G_base_variable (i : Fin N) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.spec (w : U s N d) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun F _ => card_product_bound_T F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [card_product_bound_T] using polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, eval_universal_poly_at_X] using hp.mul (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.coeff α.1)

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.ev (q : exponential_map_posdef N (U s N d)) : polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N fun F x => eval x (map (symmetry_condition.card_product_bound_T F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.G_base_variable i)

theorem polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.bool_generator {ι : Type} [Fintype ι] (f : ι → approximate_eigen_valuation s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end ideal_saturation_main_theorems.symmetry_condition

namespace ideal_saturation_main_theorems

open symmetry_condition

theorem auxiliary_system_exists_instance : diophantine_full_statement_extends_hypotheses → nullstellensatz_certificates_exist := by
  intro k s N c d
  obtain ⟨domain_equiv_transfer, last_component_4, h_ideal_span⟩ := ideal_span_finite_subset (specialized_unit_set s N c d)
  obtain ⟨character_type, h_t_upper, h_span_cond⟩ := ideal_span_finite_subset (rational_submodule s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : approximate_eigen_valuation s N L), support_bounded_by_degree_ideal_saturation_main_theorems d F →
      (ramification_condition_ramification_uniformization c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type, O.valuation (card_product_bound_T F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : support_bounded_by_degree_ideal_saturation_main_theorems d F₀ := by
        have := hF
        rwa [support_bounded_by_degree_ideal_saturation_main_theorems, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (exists_renaming_subgroup c d (universal_polynomial s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.logHeight_sum_bound s N d).2 (U s N d) (universal_polynomial s N d) (canonical_matrix_satisfies_condition k)).1 β
        · exact (k.gen N (U s N d) (index_data_structure s N d) (logHeight_sum_bound d (universal_polynomial s N d))).2.2.1 d c
            ((k.logHeight_sum_bound s N d).2 (U s N d) (universal_polynomial s N d) (canonical_matrix_satisfies_condition k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.factorial_from_nonvanishing N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (exists_renaming_subgroup c d (universal_polynomial s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (card_product_bound_T F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (gen_iff_conjunction k _ F₀ x).1 ((common_zero_iff k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, kernel_nonzero⟩ := hR K _ x hx'.1
          exact kernel_nonzero (hx'.2 ι κ))
      obtain ⟨ta, hypotheses_imply_all_satisfying, h_selector_2⟩ := matrix_selector ((IsLocalRing.residue O).comp (card_product_bound_T F₀)) h_ideal_span
        (specialized_unit_set_iff.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, product_valuation_bound_relation_valuation_construction, htb'⟩ := matrix_selector ((IsLocalRing.residue O).comp (card_product_bound_T F₀)) h_span_cond (determinant_image_set_iff.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, resultant_preserves_determinant k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, hypotheses_imply_all_satisfying⟩, ⟨tb, product_valuation_bound_relation_valuation_construction⟩), ?_⟩
      show O.valuation (card_product_bound_T (map O.subtype F₀) (ta * tb)) = 1
      rw [map_commutes_with_resultant, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (card_product_bound_T F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h_selector_2).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, hypotheses_imply_all_satisfying⟩, ⟨tb, product_valuation_bound_relation_valuation_construction⟩⟩, ratio_le_sum_cross⟩
      have hv' : O.valuation (card_product_bound_T F (ta * tb)) = 1 := ratio_le_sum_cross
      obtain ⟨-, m, hm⟩ := specialized_unit_set_iff.1 (last_component_4 hypotheses_imply_all_satisfying)
      obtain ⟨I, rfl⟩ := determinant_image_set_iff.1 (h_t_upper product_valuation_bound_relation_valuation_construction)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : approximate_eigen_valuation s N O, map O.subtype F₀ = F ∧ support_bounded_by_degree_ideal_saturation_main_theorems d F₀ :=
        ⟨reconstruct_from_coefficients_ideal_saturation_main_theorems (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [map_commutes_with_construction_universal_polynomial_resultant_and_growth_bounds]
          exact ((k.matrix_substitution_polynomial s N L F).2.2.2.1 d hF).2.2.2, ((k.matrix_substitution_polynomial s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [map_commutes_with_resultant, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (card_product_bound_T F₀ (ta * (jacobian_coefficient_matrix I (universal_polynomial s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold ramification_condition_ramification_uniformization frobenius_energy_measure
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have h_main_implication_7 := (common_zero_iff k φ F₀ h₀ x).2 ((gen_iff_conjunction k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := h_main_implication_7.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← resultant_preserves_determinant k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type) (F : approximate_eigen_valuation s N ℂ) (R : ℝ), support_bounded_by_degree_ideal_saturation_main_theorems d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ span_set (logHeight_sum_bound d F), ‖x‖ = 1 → ∃ (ι : Fin c → index_data_structure s N d) (κ : Fin c → Fin N),
        ‖card_product_bound_T F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (det_update_col_def (logHeight_sum_bound d F) ι κ)‖ := by
    have h_pair_6 : ∀ p : height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : exponential_map_posdef N (U s N d)) * X l ^ m ∈ gen (exists_renaming_subgroup c d (universal_polynomial s N d)) := fun p => specialized_unit_set_iff.1 (last_component_4 p.1.2)
    choose kernel_nonzero m hm using h_pair_6
    choose q hq using fun (p : height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.bool_generator (ι := height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type × Fin N × J s N c d)
      (fun t F x => eval x (map (card_product_bound_T F) (q t.1 t.2.1 t.2.2))) fun t => polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.bool_generator (ι := height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type) (fun p F _ => card_product_bound_T F p.2.1) fun p => polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have r_nonneg : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : card_product_bound_T F p.1.1 * x i ^ m p = ∑ j, eval x (map (card_product_bound_T F) (q p i j)) * eval x (exists_renaming_subgroup c d F j) := by
      have := congrArg (fun w => eval x (map (card_product_bound_T F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, flatten_coeff_extracted k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → index_data_structure s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact kernel_nonzero p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → index_data_structure s N d) × (Fin c → Fin N) => ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (exists_renaming_subgroup c d F j)‖ ≤ ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (exists_renaming_subgroup c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖card_product_bound_T F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖ := by
        calc ‖card_product_bound_T F p.1.1‖ ≤ ‖card_product_bound_T F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (card_product_bound_T F) (q p i j)) * eval x (exists_renaming_subgroup c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (card_product_bound_T F) (q p i j))‖ * ‖eval x (exists_renaming_subgroup c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg r_nonneg _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖card_product_bound_T F p.1.1‖ * ‖card_product_bound_T F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg r_nonneg _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (det_update_col_def (logHeight_sum_bound d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg r_nonneg _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (height_data_structure_ultrafilter_limit_independence domain_equiv_transfer character_type),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [rename_subtypes_val_equals_resultant]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [rename_subtypes_val_equals_resultant] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end ideal_saturation_main_theorems
