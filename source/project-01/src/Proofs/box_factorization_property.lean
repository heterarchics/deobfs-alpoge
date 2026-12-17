module

public import Proofs.circuit_complexity_encoding_10
public import Proofs.bounded_rank_factorization_2
public import Proofs.approximation_circuit_encoding
import Proofs.circuit_complexity_encoding_5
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

structure box_parameter where
  poly_range_in_domain : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add box_parameter := ⟨fun p q => ⟨p.poly_range_in_domain + q.poly_range_in_domain, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def box_parameter.Le (p q : box_parameter) : Prop := p.poly_range_in_domain ≤ q.poly_range_in_domain ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def merge_two_families {S : Type} (z : bool_vec T → ι → F) (a b : bool_vec T → S → F) : bool_vec T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (dual_basis_structure_galois_valuation_descent : Frame) (h i : ℕ) (p : box_parameter) [Fintype ι] (f : (bool_vec T → ι → F) → weight_data) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (bool_vec T → ι ⊕ Bool × S → F) → weight_data), card S ≤ p.S ∧ expressible_by_small_shifted_circuit_single p.s p.α B ∧
    (∀ x, hermitian_norm dual_basis_structure_galois_valuation_descent.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.poly_range_in_domain) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + dual_basis_structure_galois_valuation_descent.s ≤ h →
      rank_approximation_property dual_basis_structure_galois_valuation_descent h i p.poly_range_in_domain c (fun z (a b : bool_vec T → S → F) => f z * is_unit_of_is_unit_submodule (a = b)) fun z a b => B (merge_two_families z a b)

def factorization_property_circuit_complexity_encoding (s α a : ℕ) (f : (bool_vec T → ι → F) → weight_data) (g : (bool_vec T → κ → F) → weight_data) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (bool_vec T → ι ⊕ A → F) → weight_data) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @expressible_by_small_shifted_circuit_single Val.nil_list _ _ s α L ∧ (∀ x, is_sign_type_value (L x)) ∧ (∀ k, depends_on_single_coord (r · k)) ∧
    ∀ x, f x = ∑ u : bool_vec T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def product_with_bool_split {Q J coproduct_type Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : weight_data :=
  ∏ g, ∏ q, homogeneous_prime_annihilator fun p => x g (q, p)
def product_without_bool_split {Q J coproduct_type Kv : Type} [Fintype Q] (x : bool_vec T → Q × J × (coproduct_type ⊕ Kv) → F) : weight_data :=
  ∏ g, ∏ q, valid_construction fun p => x g (q, p)
def product_no_Q_index {J coproduct_type Kv : Type} (x : bool_vec T → J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : weight_data :=
  homogeneous_prime_annihilator (J := bool_vec T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (bool_vec T → ι → F) → weight_data) (g : (bool_vec T → κ → F) → weight_data) (x : bool_vec T → ι ⊕ κ → F) : weight_data :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (dual_basis_structure_galois_valuation_descent : Frame) (T h i : ℕ) (p : box_parameter)
def polynomial_growth_bound_universal_polynomial_resultant_and_growth_bounds (W N τ v : ℕ) : Prop := ∀ (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card coproduct_type ≤ τ → card Kv ≤ v → Box dual_basis_structure_galois_valuation_descent h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
def box_bound_combined (W N b : ℕ) : Prop := ∀ (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card coproduct_type + card Kv ≤ b → Box dual_basis_structure_galois_valuation_descent h i p (product_without_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
def box_bound_no_Q (N τ v : ℕ) : Prop := ∀ (J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv],
  card J ≤ N → card coproduct_type ≤ τ → card Kv ≤ v → Box dual_basis_structure_galois_valuation_descent h i p (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
end

def flatness_bound_condition (V : Val) (dual_basis_structure_galois_valuation_descent : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  dual_basis_structure_galois_valuation_descent.Flat i₀ i₁ h ∧ dual_basis_structure_galois_valuation_descent.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, sign_type_approximability (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.compatibility_condition_extension_data_boundedness j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ dual_basis_structure_galois_valuation_descent.D

section
variable {s s' α α' a a' : ℕ} {f : (bool_vec T → ι → F) → weight_data} {g : (bool_vec T → κ → F) → weight_data} {k : (bool_vec T → κ' → F) → weight_data}
lemma factorization_property_circuit_complexity_encoding.mono (H : factorization_property_circuit_complexity_encoding s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : factorization_property_circuit_complexity_encoding s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @uniformly_expressible_family.mono Val.nil_list _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma factorization_property_circuit_complexity_encoding.trans (H : factorization_property_circuit_complexity_encoding s α a f g) (H' : factorization_property_circuit_complexity_encoding s' α' a' g k) : factorization_property_circuit_complexity_encoding (s + s') (α + α') (a + a') f k := by
  let := Val.nil_list
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, depends_on_single_coord (φ · j) := by
    rintro (j | j)
    exacts [(hr j).multi_poly_index_map ρ, .G_base_variable _]
  have h_rho_5 (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.multi_poly_index_map ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => composition_preserves_circuit_complexity_encoding (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', sum_elim_decomposition_circuit_complexity_encoding, mul_sum, mul_assoc, φ, h_rho_5, Sum.elim_inr]
lemma factorization_property_circuit_complexity_encoding.comp (r : (ι → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) : factorization_property_circuit_complexity_encoding 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.nil_list
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (uniformly_expressible_family.implies_loc constant_one_is_low_complexity).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .one_2, fun j => (hr j).multi_poly_index_map _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {dual_basis_structure_galois_valuation_descent : Frame} {h i i₁ : ℕ} {p q : box_parameter}
private lemma Box.box_extend_same_offset (H : Box dual_basis_structure_galois_valuation_descent h i p f) (e : p.Le q) (he : q.poly_range_in_domain = p.poly_range_in_domain) : Box dual_basis_structure_galois_valuation_descent h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans bounded_rational_projection_from_linear_map, hB.mono e2 phi_preserves_sum_condition fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box dual_basis_structure_galois_valuation_descent h i p f) (e : p.Le q) (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + q.poly_range_in_domain) h) : Box dual_basis_structure_galois_valuation_descent h i q f := by
  refine Box.box_extend_same_offset (p := { p with poly_range_in_domain := q.poly_range_in_domain }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.entropy_weight (hF.sub_2 (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box dual_basis_structure_galois_valuation_descent h i p f) (e : ∀ x, f' x = f x) : Box dual_basis_structure_galois_valuation_descent h i p f' := by rwa [funext e]
lemma Box.of_le_pow_two (H : @expressible_by_small_shifted_circuit_single Val.nil_list _ _ s α f) (hf : ∀ x, is_sign_type_value (f x)) : Box dual_basis_structure_galois_valuation_descent h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (uniformly_expressible_family.self_application H).multi_poly_index_map _,
    fun x => ⟨by simpa using (hf _).bounded_z_le_R, (hf _).poly_range_in_domain⟩, fun c _ =>
      (rank_approximation_property.Le_refl _).congr (fun _ _ _ => rfl) fun z a b => by simp [merge_two_families, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def sum_map_inl_embedding : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma elim_inl_compose_eq (z : bool_vec T → ι → F) (a b : bool_vec T → S ⊕ S' → F) (g : bool_vec T) :
    merge_two_families z a b g ∘ sum_map_inl_embedding = merge_two_families z (equiv_sum_collapse _ S S' a).1 (equiv_sum_collapse _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma elim_inr_eq (w : bool_vec T → κ → F) (z : bool_vec T → ι → F) (a b : bool_vec T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => merge_two_families z a b g (.inr (p.1, .inr p.2))) =
      merge_two_families w (equiv_sum_collapse _ S S' a).2 (equiv_sum_collapse _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.Box_extend {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (bool_vec T → (ι ⊕ Bool × S) ⊕ A → F) → weight_data)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, depends_on_single_coord (r · j)) (hL : expressible_by_small_shifted_circuit_single s α L)
    (hn : ∀ x, hermitian_norm dual_basis_structure_galois_valuation_descent.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ support_in_range 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + dual_basis_structure_galois_valuation_descent.s ≤ h → rank_approximation_property dual_basis_structure_galois_valuation_descent h i e c (fun z (a b : bool_vec T → S → F) => f z * is_unit_of_is_unit_submodule (a = b))
      fun z a b => ∑ u : bool_vec T → A → F, L (fun g => Sum.elim (merge_two_families z a b g) (u g)) *
        g fun h => r (Sum.elim (merge_two_families z a b h) (u h))) (H' : Box dual_basis_structure_galois_valuation_descent h (i + e) p g) :
    Box dual_basis_structure_galois_valuation_descent h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, h_polarization, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map sum_map_inl_embedding id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, depends_on_single_coord (φ · j) := by
    rintro (j | j)
    exacts [(hr j).multi_poly_index_map ρ, .G_base_variable _]
  have h_rho_5 (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ sum_map_inl_embedding) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : bool_vec T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.multi_poly_index_map ρ).mul (hB.comp φ hφ)).G_sum.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (weight_finset_sum_le_public _ _).trans ((sum_bound_function_space (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact height_mul_le_pow (hn _).1 (h_polarization _).1
    · rw [add_right_comm]
      rfl
  · change support_in_range 0 (i + (e + p.poly_range_in_domain)) _
    rw [← add_assoc]
    exact support_in_range.G_sum fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (h_polarization _).2
  change c + (m + card A + p.cm) * 2 ^ T + dual_basis_structure_galois_valuation_descent.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).pad_prefix (bool_vec T → S' → F)).approx_eq_equiv (equiv_sum_collapse _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).derivative_region
    (fun z (a b : bool_vec T → S → F) (u : bool_vec T → A → F) => L fun g => Sum.elim (merge_two_families z a b g) (u g))
    (fun z a b u g => r (Sum.elim (merge_two_families z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_bound_function_space fun _ => (hn _).1).approx_eq_equiv (equiv_sum_collapse _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [indicator_equality_product_under_equiv, mul_assoc]
  · simp only [φ, h_rho_5, elim_inl_compose_eq, Sum.elim_inl, elim_inr_eq]
lemma Box.use (H : factorization_property_circuit_complexity_encoding s α a f g) (H' : Box dual_basis_structure_galois_valuation_descent h i p g) : Box dual_basis_structure_galois_valuation_descent h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have h_rho_5 (z : bool_vec T → ι → F) (a b : bool_vec T → Empty → F) (g : bool_vec T) (u : A → F) :
      Sum.elim (merge_two_families z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.Box_extend (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).multi_poly_index_map ρ) ((uniformly_expressible_family.self_application hL).multi_poly_index_map ρ)
    (fun x => ⟨by simpa using (hs _).bounded_z_le_R, (hs _).poly_range_in_domain⟩)
    (fun c _ => (rank_approximation_property.Le_refl _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').box_extend_same_offset ?_ (add_comm _ _)
  · simp only [h_rho_5, e z, Subsingleton.elim a b, prop_to_field_indicator_true, mul_one]
  · change 0 + p.poly_range_in_domain ≤ p.poly_range_in_domain + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box dual_basis_structure_galois_valuation_descent h i p f) (H' : Box dual_basis_structure_galois_valuation_descent h (i + p.poly_range_in_domain) q g) (hf : ∀ x, is_sign_type_value (f x)) (hg : ∀ x, is_sign_type_value (g x))
    (hF : dual_basis_structure_galois_valuation_descent.Flat i (i + (p.poly_range_in_domain + q.poly_range_in_domain)) h) : Box dual_basis_structure_galois_valuation_descent h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have h_rho_5 (z : bool_vec T → ι ⊕ κ → F) (a b : bool_vec T → S → F) (u : bool_vec T → Empty → F) :
      (fun g j => Sum.elim (merge_two_families z a b g) (u g) (ρ j)) = merge_two_families (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.Box_extend (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .G_base_variable _) (hB.multi_poly_index_map ρ) (fun x => hn _) (fun c hc => ((hR c hc).weighted_by_measure (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').box_extend_same_offset ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [h_rho_5, Fintype.sum_unique]
    rfl
  · change p.poly_range_in_domain + q.poly_range_in_domain ≤ p.poly_range_in_domain + q.poly_range_in_domain ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.pad_prefix (H : Box dual_basis_structure_galois_valuation_descent h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (bool_vec T → ι ⊕ Bool × S → F) → weight_data, expressible_by_small_shifted_circuit_single (p.s + card S) p.α B ∧
    (∀ x, hermitian_norm dual_basis_structure_galois_valuation_descent.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ support_in_range 0 (i + p.poly_range_in_domain) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + dual_basis_structure_galois_valuation_descent.s ≤ h →
      rank_approximation_property dual_basis_structure_galois_valuation_descent h i p.poly_range_in_domain c (fun z (a b : bool_vec T → S → F) => f z * is_unit_of_is_unit_submodule (a = b)) fun z a b => B (merge_two_families z a b) := by
  obtain ⟨S₀, _, B, h_regulator_bound, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (h_regulator_bound.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (bool_vec T → S → F) ≃ (bool_vec T → S₀ → F) × (bool_vec T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (equiv_sum_collapse _ S₀ R)
  have h_rho_5 (z : bool_vec T → ι → F) (a b : bool_vec T → S → F) :
      (fun g j => merge_two_families z a b g (ρ j)) = merge_two_families z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * is_unit_of_is_unit_submodule ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain⟩, fun c hc => ?_⟩
  · exact ((hB.multi_poly_index_map ρ).mul (equality_indicator_composition _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact height_mul_le_pow (m := 0) (hn _).1 (by simpa using weight_valuation_le_one _)
  · refine (((hR c hc).pad_prefix (bool_vec T → R → F)).approx_eq_equiv E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, prop_to_field_indicator_mul, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [h_rho_5]
      rfl
end

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
