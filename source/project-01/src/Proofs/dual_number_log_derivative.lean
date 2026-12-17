module

public import Proofs.resultant_separation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.dual_number_valuation
open Finset

theorem H_elements_are_nonzero {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : valuation_subring_structure O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem mv_coeff_univariate_product {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with h_p_def_4
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [h_p_def_4, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem derivation_log_product_rule_dual_number_valuation {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem dual_number_prod_fst_dual_number_valuation {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : valuation_subring_structure O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def residue_map_dual_number_valuation (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def codimension_irreducible_component_dimension_3 (y : Ω) : Ω := D y / y - 𝒲.ch y

def good_element_predicate_dual_number_valuation (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def dual_number_construction (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * residue_map_dual_number_valuation ρ (codimension_irreducible_component_dimension_3 𝒲 D y))

omit [CharZero Ω] in
theorem extend_val_on_submonoid {y : Ω} (h : y ∈ O) : residue_map_dual_number_valuation ρ y = ρ ⟨y, h⟩ := by simp [residue_map_dual_number_valuation, h]

omit [CharZero Ω] in
theorem extend_val_additive {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    residue_map_dual_number_valuation ρ (y + y') = residue_map_dual_number_valuation ρ y + residue_map_dual_number_valuation ρ y' := by
  rw [extend_val_on_submonoid ρ hy, extend_val_on_submonoid ρ hy', extend_val_on_submonoid ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem extend_val_finset_sum {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    residue_map_dual_number_valuation ρ (∑ i ∈ s, f i) = ∑ i ∈ s, residue_map_dual_number_valuation ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, extend_val_on_submonoid ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, extend_val_additive ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem extend_val_zero_iff_val_lt_one (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : residue_map_dual_number_valuation ρ y = 0 ↔ O.valuation y < 1 := by
  rw [extend_val_on_submonoid ρ h, hρ]

theorem derivative_maps_into_O {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : codimension_irreducible_component_dimension_3 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem derivative_preserves_one : good_element_predicate_dual_number_valuation 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem derivative_preserves_mul {y y' : Ω} (hy : good_element_predicate_dual_number_valuation 𝒲 D y)
    (hy' : good_element_predicate_dual_number_valuation 𝒲 D y') : good_element_predicate_dual_number_valuation 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨h_witness_23, h_key_input⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hy_eq, hy_right⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_witness_23 y' hy_eq).1, ?_⟩
  rw [derivation_log_product_rule_dual_number_valuation D (H_elements_are_nonzero 𝒲 h_witness_23) (H_elements_are_nonzero 𝒲 hy_eq)]
  exact add_mem h_key_input hy_right

@[simp] theorem coercion_fst_eq_chi (y : Ω) : (dual_number_construction ρ χ 𝒲 D y).fst = χ y := by simp [dual_number_construction]

@[simp] theorem coercion_snd_eq_chi_times_extend (y : Ω) :
    (dual_number_construction ρ χ 𝒲 D y).snd = χ y * residue_map_dual_number_valuation ρ (codimension_irreducible_component_dimension_3 𝒲 D y) := by simp [dual_number_construction]

theorem coercion_maps_zero_to_zero : dual_number_construction ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem coercion_maps_one_to_one (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    dual_number_construction ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : codimension_irreducible_component_dimension_3 𝒲 D 1 = -𝒲.ch 1 := by simp [codimension_irreducible_component_dimension_3]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [coercion_snd_eq_chi_times_extend, hm, (extend_val_zero_iff_val_lt_one ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem coercion_preserves_mul (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : good_element_predicate_dual_number_valuation 𝒲 D y) (hy' : good_element_predicate_dual_number_valuation 𝒲 D y') :
    dual_number_construction ρ χ 𝒲 D (y * y') = dual_number_construction ρ χ 𝒲 D y * dual_number_construction ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨h_witness_23, h_key_input⟩
  · rw [zero_mul, coercion_maps_zero_to_zero, zero_mul]
  rcases hy' with rfl | ⟨hy_eq, hy_right⟩
  · rw [mul_zero, coercion_maps_zero_to_zero, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y h_witness_23 y' hy_eq
  have hl := derivation_log_product_rule_dual_number_valuation D (H_elements_are_nonzero 𝒲 h_witness_23) (H_elements_are_nonzero 𝒲 hy_eq)
  have h_algebra_map_mem_2 : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : codimension_irreducible_component_dimension_3 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      codimension_irreducible_component_dimension_3 𝒲 D y + codimension_irreducible_component_dimension_3 𝒲 D y' := by
    simp only [codimension_irreducible_component_dimension_3, hl]; ring
  have h1 : codimension_irreducible_component_dimension_3 𝒲 D (y * y') ∈ O := derivative_maps_into_O 𝒲 D hH (by rw [hl]; exact add_mem h_key_input hy_right)
  have hres := congrArg (residue_map_dual_number_valuation ρ) hd
  rw [extend_val_additive ρ h1 h_algebra_map_mem_2, (extend_val_zero_iff_val_lt_one ρ hρ h_algebra_map_mem_2).2 hκ, add_zero,
    extend_val_additive ρ (derivative_maps_into_O 𝒲 D h_witness_23 h_key_input) (derivative_maps_into_O 𝒲 D hy_eq hy_right)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, coercion_snd_eq_chi_times_extend, coercion_snd_eq_chi_times_extend, coercion_snd_eq_chi_times_extend, coercion_fst_eq_chi, coercion_fst_eq_chi, hres,
    map_mul]
  ring

theorem coercion_preserves_finprod (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, good_element_predicate_dual_number_valuation 𝒲 D (f i)) :
    good_element_predicate_dual_number_valuation 𝒲 D (∏ i ∈ s, f i) ∧
      dual_number_construction ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, dual_number_construction ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨derivative_preserves_one 𝒲 D, by rw [prod_empty, prod_empty, coercion_maps_one_to_one ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, coercion_preserves_mul ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨derivative_preserves_mul 𝒲 D ha' h1, rfl⟩

theorem coercion_preserves_pow (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : good_element_predicate_dual_number_valuation 𝒲 D y) (k : ℕ) :
    good_element_predicate_dual_number_valuation 𝒲 D (y ^ k) ∧ dual_number_construction ρ χ 𝒲 D (y ^ k) = dual_number_construction ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact derivative_preserves_one 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, coercion_maps_one_to_one ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, coercion_preserves_mul ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨derivative_preserves_mul 𝒲 D ih.1 hy, rfl⟩

theorem coercion_preserves_factorization_product (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, good_element_predicate_dual_number_valuation 𝒲 D (q m)) (e : Fin n → ℕ) :
    good_element_predicate_dual_number_valuation 𝒲 D (∏ m, q m ^ e m) ∧
      dual_number_construction ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, dual_number_construction ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := coercion_preserves_finprod ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (coercion_preserves_pow ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (coercion_preserves_pow ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem sum_snd_components_vanishes [Nontrivial R] [IsAlgClosed Ω] (h_roth_theorem : valuation_ratio_bound_height_bound_roth_theorem)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, good_element_predicate_dual_number_valuation 𝒲 D (F l))
    (hP : ∀ j, 𝒲.witt_congruence_pair D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (dual_number_construction ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [coercion_snd_eq_chi_times_extend]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := h_roth_theorem Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← mv_coeff_univariate_product] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have h_t_filter_eq : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have type_nonempty : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl h_last_bound_2
    rw [h_t_filter_eq, mem_filter, h_last_bound_2, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have neg_inner_in_o : ∀ l ∈ T, codimension_irreducible_component_dimension_3 𝒲 D (F l) ∈ O := fun l hl =>
    derivative_maps_into_O 𝒲 D ((hF l).resolve_left (type_nonempty l hl)).1 ((hF l).resolve_left (type_nonempty l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * residue_map_dual_number_valuation ρ (codimension_irreducible_component_dimension_3 𝒲 D (F l)) = χ (F l₀) * residue_map_dual_number_valuation ρ (codimension_irreducible_component_dimension_3 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← h_t_filter_eq, ← extend_val_finset_sum ρ T _ neg_inner_in_o,
    (extend_val_zero_iff_val_lt_one ρ hρ (sum_mem neg_inner_in_o)).2 hcan, mul_zero]

end Dual

def list_to_finsupp {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem product_decomposition_by_weight {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ list_to_finsupp M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [list_to_finsupp, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem dual_number_product_vanishing {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ list_to_finsupp M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ list_to_finsupp M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [product_decomposition_by_weight, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end bounded_height_framework_2.V.height_bound_roth_theorem.dual_number_valuation
