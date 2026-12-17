module

public import Proofs.circuit_complexity_encoding_2
public import Proofs.poly_circuit_encoding
import Proofs.pushforward_norm_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def exterior_clifford_module_structure [Val] (dual_basis_structure_galois_valuation_descent : Frame) (i c : ℕ) (p : box_parameter) [Fintype ι] (f : (bool_vec T → ι → F) → weight_data)
    (g : (bool_vec T → κ → F) → weight_data) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (bool_vec T → ι ⊕ A → F) → weight_data) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    expressible_by_small_shifted_circuit_single p.s p.α L ∧ (∀ x, hermitian_norm dual_basis_structure_galois_valuation_descent.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.poly_range_in_domain) (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ h, rank_approximation_property dual_basis_structure_galois_valuation_descent h i p.poly_range_in_domain c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : bool_vec T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma linear_map_composition_preserves_property {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : depends_on_single_coord φ) (hr : ∀ k, depends_on_single_coord (r · k)) :
    depends_on_single_coord fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma function_space_cardinality_bound {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (bool_vec T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (bool_vec T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_weight_bound_circuit_complexity_encoding_2 {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (bool_vec T → A → F) → weight_data}
    (hw : ∀ u, hermitian_norm D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, hermitian_norm D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact card_weighted_sum_bound (function_space_cardinality_bound h) hw

private lemma power_two_monotone {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma rank_approximation_property.box_sum_combination_lemma {dual_basis_structure_galois_valuation_descent : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → weight_data} (H : rank_approximation_property dual_basis_structure_galois_valuation_descent h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → weight_data)
    (r : Z' → A → Z) (he : ∀ z y, support_in_range 0 i (M z y)) (hn : ∀ z, ∑ y, hermitian_norm dual_basis_structure_galois_valuation_descent.D (M z y) ≤ 2 ^ m) :
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.derivative_region (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).approx_eq_equiv
    (Equiv.punitProd Unit).symm

private lemma Box.mono_eq_product_powers [Val] [Fintype ι] {dual_basis_structure_galois_valuation_descent : Frame} {h i : ℕ} {p q : box_parameter} {f : (bool_vec T → ι → F) → weight_data}
    (H : Box dual_basis_structure_galois_valuation_descent h i p f) (h0 : p.poly_range_in_domain = q.poly_range_in_domain) (e : p.Le q) : Box dual_basis_structure_galois_valuation_descent h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := e
  refine ⟨S, _, B, hS.trans bounded_rational_projection_from_linear_map, hB.mono e2 phi_preserves_sum_condition fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (power_two_monotone e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {dual_basis_structure_galois_valuation_descent : Frame} {i c c' s α a : ℕ} {p q : box_parameter}
  {f : (bool_vec T → ι → F) → weight_data} {g : (bool_vec T → κ → F) → weight_data} {k : (bool_vec T → κ' → F) → weight_data}
lemma exterior_clifford_module_structure.mono (H : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c p f g) (hc : c' ≤ c) (h0 : p.poly_range_in_domain = q.poly_range_in_domain) (h : p.Le q) : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := h
  exact ⟨A, _, L, r, hA.trans bounded_rational_projection_from_linear_map, hL.mono e2 phi_preserves_sum_condition fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (power_two_monotone e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma exterior_clifford_module_structure.of_le_pow_two (H : factorization_property_circuit_complexity_encoding s α a f g) : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, uniformly_expressible_family.lift' (V := Val.nil_list) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).bounded_z_le_R, (hs x).poly_range_in_domain⟩, hr,
    fun h => (rank_approximation_property.Le_refl _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma exterior_clifford_module_structure.trans (H : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c p f g) (H' : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent (i + p.poly_range_in_domain) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have sum_elim_fst z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have snd_sum_elim z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, sum_elim_fst, Sum.elim_inr]
  have h_depends_on_coord : ∀ j, depends_on_single_coord (snd · j) := by
    rintro (j | j)
    exacts [(hr j).multi_poly_index_map _, .G_base_variable _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.multi_poly_index_map _).mul (hL'.comp snd h_depends_on_coord), fun x => ⟨?_, ?_⟩, fun j => linear_map_composition_preserves_property (hr' j) h_depends_on_coord, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (height_mul_le_pow (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show support_in_range 0 (i + (p.poly_range_in_domain + q.poly_range_in_domain)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).box_sum_combination_lemma
      (fun (z : bool_vec T → ι → F) (u : bool_vec T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_weight_bound_circuit_complexity_encoding_2 hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [sum_elim_decomposition_circuit_complexity_encoding, sum_elim_fst, snd_sum_elim, mul_sum, mul_assoc]

lemma exterior_clifford_module_structure.both (H : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c p f g) (hk : ∀ x, is_sign_type_value (k x)) : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have sum_elim_own z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.multi_poly_index_map _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.G_base_variable _, (hr j).multi_poly_index_map _]
  · have coproduct_filter_object := rank_approximation_property.box_sum_combination_lemma (c := c) (m := 0) (hR h)
      (fun (z : bool_vec T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).poly_range_in_domain) fun z => by simpa using (hk _).bounded_z_le_R
    refine coproduct_filter_object.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [decomposition_data_ball_containment_transcendence.both, Fintype.sum_unique]
    · simp only [decomposition_data_ball_containment_transcendence.both, Fintype.sum_unique, sum_elim_own, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma card_bound_with_both (𝓛 : complex_structure_circuit_complexity_encoding) (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.sequence_growth_condition → F) → weight_data) :
    factorization_property_circuit_complexity_encoding (card 𝓛.W_x_T_l * card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.W_x_T_l * card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1)) (𝓛.stab_sup_pi Φ)
      (both (product_no_Q_index (J := 𝓛.bounded_valuation_growth) (coproduct_type := 𝓛.coproduct_type) (Kv := bool_vec (𝓛.l + 1))) Φ) := by
  let A := (𝓛.W_x_T_l × 𝓛.quasi_norm_structure) × bool_vec (𝓛.l + 1)
  have hA : card A = card 𝓛.W_x_T_l * card 𝓛.quasi_norm_structure * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, is_unit_of_is_unit_submodule (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.case_split_fn (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => is_sign_type_value.prod_2 fun g => is_sign_type_value.is_unit_of_is_unit_submodule _, ?_, fun x => ?_⟩
  · let _ := Val.nil_list
    have v (j : 𝓛.iteration_data ⊕ A) : depends_on_single_coord fun x : 𝓛.iteration_data ⊕ A → F => x j := .G_base_variable j
    exact uniformly_expressible_family.implies_loc (degree_monotone_circuit_complexity_encoding (measurable_forall fun a : A => measurable_ternary_op (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .G_base_variable _
  · simp only [complex_structure_circuit_complexity_encoding.stab_sup_pi, both, product_no_Q_index, prod_ite_eq_ite_all, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def box_decomposition_property [Val] (dual_basis_structure_galois_valuation_descent : Frame) (𝓛 : complex_structure_circuit_complexity_encoding) (E : (𝓛.sequence_growth_condition → F) → weight_data) (h i₁ k₁ c m i₂ r : ℕ) (p : box_parameter) : Prop :=
  ∃ mid : (bool_vec 𝓛.T → 𝓛.iteration_data → F) → weight_data,
    rank_approximation_property dual_basis_structure_galois_valuation_descent h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) z) (fun z _ _ => mid z) ∧
    (∀ x, hermitian_norm dual_basis_structure_galois_valuation_descent.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ support_in_range 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.poly_range_in_domain ≤ r → Box dual_basis_structure_galois_valuation_descent h i p mid

theorem box_decomposition_from_relation [Val] {dual_basis_structure_galois_valuation_descent : Frame} {𝓛 : complex_structure_circuit_complexity_encoding} {E : (𝓛.sequence_growth_condition → F) → weight_data} [Fintype κ] {g : (bool_vec 𝓛.T → κ → F) → weight_data}
    {h i₁ c i₂ r : ℕ} {p q : box_parameter} (H : exterior_clifford_module_structure dual_basis_structure_galois_valuation_descent i₁ c p (𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E)) g) (hg : ∀ x, is_sign_type_value (g x))
    (hi : i₁ + p.poly_range_in_domain ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.poly_range_in_domain ≤ r → Box dual_basis_structure_galois_valuation_descent h i q g) :
    box_decomposition_property dual_basis_structure_galois_valuation_descent 𝓛 E h i₁ p.poly_range_in_domain c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(weight_finset_sum_le_public _ _).trans (sum_weight_bound_circuit_complexity_encoding_2 hA fun u => ?_), support_in_range.G_sum fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact sup_det_mul_bound.trans ((mul_le_of_le_one_right (sup_det_nonneg _ _) (hg _).bounded_z_le_R).trans (hn _).1)
  · exact (hn _).2.mul (hg _).poly_range_in_domain
  let own (x : (𝓛.iteration_data ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.iteration_data ⊕ A) : F := x (j.map .inl id)
  have h_merge_elim z a b u g : own (Sum.elim (merge_two_families (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.Box_extend (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).multi_poly_index_map _) (hL.multi_poly_index_map _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (rank_approximation_property.Le_refl _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).mono_eq_product_powers (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [h_merge_elim, indicator_of_true (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma product_expansion_trivial {Q sequence_growth_condition : Type} [Fintype Q] {t : ℕ} (E : (sequence_growth_condition → F) → weight_data) :
    factorization_property_circuit_complexity_encoding 0 0 0 (product_of_evaluations_circuit_complexity_encoding (T := T) (J := Q × bool_vec t) E)
      (product_of_evaluations_circuit_complexity_encoding (J := Q) fun x : bool_vec t × sequence_growth_condition → F => ∏ g, E fun k => x (g, k)) := by
  convert factorization_property_circuit_complexity_encoding.comp (T := T) (g := product_of_evaluations_circuit_complexity_encoding (J := Q) fun x : bool_vec t × sequence_growth_condition → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × bool_vec t) × sequence_growth_condition → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .G_base_variable _) using 2 with x
  simp only [product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
