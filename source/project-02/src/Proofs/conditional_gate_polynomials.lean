module

public import Proofs.field_encoding_injectivity
public import Proofs.degree_bound_embedding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {ι : Type}

def interleave_bool_pair (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : Fin 4 → index_pair_type_circuit_complexity_encoding x w → F :=
  ![y false, fun q => t (false, q), y true, fun q => t (true, q)]

def conditional_polynomial_sum (S : degree_bound_structure D i p x w s) (c : Fin (x + 1)) (b : Bool) (θ : Unit × Fin w → F) (y : index_pair_type_circuit_complexity_encoding x w → F)
    (f₁ : index_pair_type_circuit_complexity_encoding c w → F) (t₁ : index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : nnreal_weighted_index :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def conditional_gate_expression (S : degree_bound_structure D i p x w s) (h b : Bool) (z y : index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : nnreal_weighted_index :=
  cond b (is_unit_of_is_unit_submodule (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : degree_bound_structure D i p x w s)

lemma polynomial_sum_is_polynomial [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {f₁ : (ι → F) → index_pair_type_circuit_complexity_encoding c w → F} {t₁ : (ι → F) → index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F}
    {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F} (hθ : ∀ k, depends_on_single_coord (θ · k)) (hy : ∀ k, depends_on_single_coord (y · k)) (hf : ∀ k, depends_on_single_coord (f₁ · k))
    (ht₁ : ∀ k, depends_on_single_coord (t₁ · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i ((x + 4) * s) fun u => conditional_polynomial_sum S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  swap
  · exact (S.degree_bound_field c 2 (fun _ => hθ _) hy hf ht₁).mono (by nlinarith) fun _ => rfl
  let κ := (ι ⊕ index_pair_type_circuit_complexity_encoding c w) ⊕ index_pair_type_circuit_complexity_encoding (x + 1 - c) w
  let r : ι → κ := fun j => .inl (.inl j)
  have v0 : ∀ q : index_pair_type_circuit_complexity_encoding c w, depends_on_single_coord fun u : κ → F => u (.inl (.inr q)) := fun _ => .block_to_move _
  have v1 : ∀ q : index_pair_type_circuit_complexity_encoding (x + 1 - c) w, depends_on_single_coord fun u : κ → F => u (.inr q) := fun _ => .block_to_move _
  refine (((S.degree_bound_field c 0 (fun k => (hθ ((), k)).reindex_chain r) (fun k => (hy k).reindex_chain r) v0 v1).mul
    (S.degree_bound_field c 1 (fun k => (hθ ((), k)).reindex_chain r) (fun k => (ht (false, k)).reindex_chain r) v0 fun k => (ht₁ k).reindex_chain r)).mul
    (S.degree_bound_field c 3 (fun k => (hθ ((), k)).reindex_chain r) (fun k => (ht (true, k)).reindex_chain r) (fun k => (hf k).reindex_chain r)
      v1)).growth_bound_finset_sum.growth_bound_finset_sum.mono ?_ fun _ => rfl
  have : (c + (x + 1 - c)) * w ≤ (x + 1) * s := Nat.mul_le_mul (by omega) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma gate_expression_is_polynomial (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F}
    (hz : ∀ k, depends_on_single_coord (z · k)) (hy : ∀ k, depends_on_single_coord (y · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i ((x + 4) * s) fun u => conditional_gate_expression S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.degree_bound_G h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, ht _, hz _, ht _]
  · refine (sigma_decomposition_and_lattice.indicator_is_good (agreement_indicator_degree_bound hz hy)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left x hs]

lemma sum_product_equals_hat (c : Fin (x + 1)) (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, conditional_polynomial_sum S c b θ (y b) f₁ t₁ t = hat S.P c (interleave_bool_pair y t) := by
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (.refl F)) _ _ fun θ => ?_
  simp only [Fintype.prod_bool, conditional_polynomial_sum, cond, mul_sum]
  refine Eq.trans (sum_congr rfl fun f₁ _ => sum_comm.trans (sum_congr rfl fun f₀ _ => sum_comm)) (sum_comm.trans ?_)
  refine sum_congr rfl fun f₀ _ => sum_congr rfl fun f₁ _ => sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  exact (mul_assoc ..).symm.trans (congrArg (· * _) (mul_comm ..))

lemma sum_equals_gate (h : Bool) (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ z, ∏ b, conditional_gate_expression S h b z (y b) t = S.G h (interleave_bool_pair y t) := by
  simp only [Fintype.prod_bool, conditional_gate_expression, cond, sum_ite_eq_right]
  rfl

def mk_word (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def index_equality_indicator (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := is_unit_of_is_unit_submodule (mk_word c q.1 = q.2)
def no_preimage_in_centers (m : Bool × Fin (x + 2) → F) (σ : approx_condition_A x w → F) : Prop := ∀ q : approx_condition_A x w, m (q.1, q.2.1) = 0 → σ q = 0
def build_index_map (c : Fin (x + 1)) (q : index_pair_type_circuit_complexity_encoding c w) : approx_condition_A x w := (true, ⟨mk_word c true, q⟩)
def pair_upper_half_state (c : Fin (x + 1)) (q : index_pair_type_circuit_complexity_encoding (x + 1 - c) w) : approx_condition_A x w := (false, ⟨mk_word c false, q⟩)

lemma sum_decomposition_by_index (c : Fin (x + 1)) (H : (index_pair_type_circuit_complexity_encoding c w → F) → (index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) → nnreal_weighted_index) :
    ∑ σ : approx_condition_A x w → F, is_unit_of_is_unit_submodule (no_preimage_in_centers (index_equality_indicator c) σ) * H (fun q => σ (build_index_map c q)) (fun q => σ (pair_upper_half_state c q)) =
      ∑ f, ∑ t, H f t := by
  have inj : (Sum.elim (build_index_map c) (pair_upper_half_state c) : _ → approx_condition_A x w).Injective := by
    rintro (q | q) (q' | q') h
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
    · cases (Prod.mk.inj h).1
    · cases (Prod.mk.inj h).1
    · cases eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2; rfl
  have := sum_extend_by_default 0 _ inj fun u => H (fun q => u (.inl q)) fun q => u (.inr q)
  rw [sum_split_sum_type_circuit_complexity_encoding_2] at this
  refine Eq.trans (sum_congr rfl fun σ _ => congrArg (· * _) (prop_to_field_indicator_iff (forall_congr' ?_))) this
  rintro ⟨h, c', q⟩
  refine imp_congr_left (prop_to_field_eq_zero_iff.trans (not_congr ⟨fun e => ?_, ?_⟩))
  · dsimp only at e
    subst e
    cases h
    exacts [⟨.inr q, rfl⟩, ⟨.inl q, rfl⟩]
  · rintro ⟨k | k, e⟩ <;> cases e <;> rfl
lemma zero_index_sum_simplifies (r : nnreal_weighted_index) : ∑ σ : approx_condition_A x w → F, is_unit_of_is_unit_submodule (no_preimage_in_centers 0 σ) * r = r := by
  simp only [no_preimage_in_centers, Pi.zero_apply, forall_const, ← funext_iff, sum_ite_eq_right]
lemma card_bound_composite_state : card (approx_condition_A x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul_right w c.2.le).trans_eq (by simp))

def state_encoding_injection : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (encode_pair_to_field none fun _ : Unit => Fin.last x) (index_equality_indicator c))
    fun h => Sum.elim (encode_pair_to_field (some h) Fin.castSucc) 0
lemma sum_elim_injective_conditional_gate_encoding_2 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' :=
  ⟨funext fun j => congrFun h (.inl j), funext fun j => congrFun h (.inr j)⟩
lemma state_encoding_is_injective : (state_encoding_injection (x := x)).Injective := by
  rintro (c | h) (c' | h') k
  · have := prop_to_field_eq_one_iff.1 ((congrFun (sum_elim_injective_conditional_gate_encoding_2 k).2 (true, mk_word c true)).symm.trans (indicator_of_true rfl))
    exact congrArg _ (Fin.ext (congrArg Fin.val this).symm)
  · cases encode_determines_t (sum_elim_injective_conditional_gate_encoding_2 k).1
  · cases encode_determines_t (sum_elim_injective_conditional_gate_encoding_2 k).1
  · cases encode_determines_t (sum_elim_injective_conditional_gate_encoding_2 k).1; rfl

def combined_weighted_product (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : index_pair_type_circuit_complexity_encoding x w → F) (σ : approx_condition_A x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (product_weighted_pair (fun j => u (.inl j)) θ) * is_unit_of_is_unit_submodule (no_preimage_in_centers (fun j => u (.inr j)) σ) * indicator_one state_encoding_injection u
    (Sum.elim (fun c => conditional_polynomial_sum S c b (restrict_theta_to_j (fun _ => Fin.last x) θ) y (fun q => σ (build_index_map c q)) (fun q => σ (pair_upper_half_state c q)) t)
      fun h => conditional_gate_expression S h b (restrict_theta_to_j Fin.castSucc θ) y t)

lemma nonzero_implies_factorization {b u θ y σ t} (h : combined_weighted_product S b u θ y σ t ≠ 0) :
    product_weighted_pair (fun j => u (.inl j)) θ ∧ no_preimage_in_centers (fun j => u (.inr j)) σ ∧ ∃ m, u = state_encoding_injection m :=
  ⟨prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    nonzero_indicator_implies_in_image (right_ne_zero_of_mul h)⟩

variable (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (σ : Bool → approx_condition_A x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F)
lemma sum_over_inl_index (c) : ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inl c)) θ (y b) (σ b) t =
    (∏ b, is_unit_of_is_unit_submodule (no_preimage_in_centers (index_equality_indicator c) (σ b))) *
      ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (y b) (fun q => σ b (build_index_map c q)) (fun q => σ b (pair_upper_half_state c q)) t := by
  rw [← sum_over_theta_identity (R := Fin (x + 1)) none (e := fun _ : Unit => Fin.last x) fun _ _ _ => rfl, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [combined_weighted_product, indicator_sum_at_image state_encoding_is_injective, prod_mul_distrib, prod_ite_eq_ite_all (X := Bool) fun _ => product_weighted_pair _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)
lemma sum_over_inr_index (h) : ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inr h)) θ (y b) (σ b) t =
    (∏ b, is_unit_of_is_unit_submodule (no_preimage_in_centers 0 (σ b))) * S.G h (interleave_bool_pair y t) := by
  rw [← sum_equals_gate, ← sum_over_theta_identity (some h) (Fin.castSucc_injective x), mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  simp only [combined_weighted_product, indicator_sum_at_image state_encoding_is_injective, prod_mul_distrib, prod_ite_eq_ite_all (X := Bool) fun _ => product_weighted_pair _ θ, forall_const]
  exact (mul_assoc ..).trans (mul_left_comm ..)

lemma double_sum_by_elim (m) : ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b (state_encoding_injection m) θ (y b) σ t =
    m.elim (hat S.P · (interleave_bool_pair y t)) (S.G · (interleave_bool_pair y t)) := by
  rw [sum_comm]
  rcases m with c | h
  · simp only [sum_over_inl_index S y (fun _ => _), prod_ite_eq_ite_all, forall_const]
    rw [sum_decomposition_by_index c fun f₁ t₁ => ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (y b) f₁ t₁ t, Sum.elim_inl, ← sum_product_equals_hat]
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  · simp only [sum_over_inr_index S y (fun _ => _), prod_ite_eq_ite_all, forall_const, zero_index_sum_simplifies, Sum.elim_inr]

abbrev parity_check_function (x w : ℕ) (h : Bool) : Bool × (index_pair_type_circuit_complexity_encoding x w ⊕ approx_condition_A x w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma at_zero_conditional_gate_encoding (h : Bool) (m : Bool × Fin (x + 2) → F) :
    is_data_bundle (parity_check_function x w h) 0 fun Y => ∏ b, is_unit_of_is_unit_submodule (no_preimage_in_centers m fun q => Y (.inl (b, .inr q))) :=
  ((is_data_bundle.finprod_2 fun b => is_data_bundle.finprod_2 fun q : approx_condition_A x w => single_restriction_degree_zero (fun _ : Unit => .inl (b, .inr q)) _ (fun _ => rfl)
    fun u => is_unit_of_is_unit_submodule (m (q.1, q.2.1) = 0 → u () = 0)).mono (by simp)).congr fun Y => by simp only [prod_ite_eq_ite_all, no_preimage_in_centers]

lemma at_offset_formula (h : Bool) (c : Fin (x + 1)) : is_data_bundle (parity_check_function x w h) ((x + 1 - mk_word c h) * w + w) fun Y =>
    ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (build_index_map c q))))
      (fun q => Y (.inl (b, .inr (pair_upper_half_state c q)))) fun q => Y (.inr q) := by
  refine (sum_degree_additivity (b := (x + 1 - mk_word c h) * w) fun θ => ?_).mono (by simp)
  let P := fun v => S.P c v fun k => θ ((), k)
  have degree_formula_local_embedding_approximation := triple_restriction_degree_zero (sd := parity_check_function x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (build_index_map c q)))
    (fun q => .inl (true, .inr (pair_upper_half_state c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (P 2)
  cases h
  · have ceiling_quotient_formula := fun f₀ => double_restriction_degree_zero (sd := parity_check_function x w false) (fun q => .inr (false, q))
      (fun q => .inl (false, .inr (pair_upper_half_state c q))) true (fun _ => rfl) (fun _ => rfl) fun X t₁ => P 1 X f₀ t₁
    have degree_zero_fn := fun f₀ => triple_restriction_degree_zero (sd := parity_check_function x w false) (fun q => .inl (false, .inl q))
      (fun q => .inr (true, q)) (fun q => .inl (false, .inr (build_index_map c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₃ f₁ => ∑ t₀, P 0 X₀ f₀ t₀ * P 3 X₃ f₁ t₀
    refine ((degree_formula_local_embedding_approximation.mul (sum_degree_additivity fun f₀ => (ceiling_quotient_formula f₀).mul (degree_zero_fn f₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [mk_word, Nat.cast_sub c.2.le]
    · refine (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_congr rfl fun f₀ _ => ?_))
      rw [mul_sum]
      exact sum_congr rfl fun t₀ _ => (mul_assoc ..).trans (mul_left_comm ..)
  · have unit_shift_lemma := fun t₀ => double_restriction_degree_zero (sd := parity_check_function x w true) (fun q => .inr (true, q))
      (fun q => .inl (false, .inr (build_index_map c q))) true (fun _ => rfl) (fun _ => rfl) fun X f₁ => P 3 X f₁ t₀
    have h_triple_restrict := fun t₀ => triple_restriction_degree_zero (sd := parity_check_function x w true) (fun q => .inl (false, .inl q))
      (fun q => .inr (false, q)) (fun q => .inl (false, .inr (pair_upper_half_state c q))) false (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun X₀ X₁ t₁ => ∑ f₀, P 0 X₀ f₀ t₀ * P 1 X₁ f₀ t₁
    refine ((degree_formula_local_embedding_approximation.mul (sum_degree_additivity fun t₀ => (h_triple_restrict t₀).mul (unit_shift_lemma t₀))).mono (le_of_eq ?_)).congr fun Y => ?_
    · simp [mk_word, Nat.cast_sub c.2.le]
    · exact (Fintype.prod_bool _).trans (congrArg₂ _ rfl (sum_comm.trans (sum_congr rfl fun t₀ _ => (sum_mul ..).symm)))

lemma at_xw (h : Bool) (G : (Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) → nnreal_weighted_index) : is_data_bundle (parity_check_function x w h) (x * w) fun Y =>
    G (interleave_bool_pair (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  have k := fun (T : (index_pair_type_circuit_complexity_encoding x w → F) → (Bool × index_pair_type_circuit_complexity_encoding x w → F) → (index_pair_type_circuit_complexity_encoding x w → F) → nnreal_weighted_index) =>
    (uniform_sd_cardinality_lift (sd := parity_check_function x w h) (fun q => .inr (h, q)) true (fun _ => by simp) fun u =>
      double_restriction_degree_zero (fun q : Bool × index_pair_type_circuit_complexity_encoding x w => .inl (q.1, .inl q.2)) (fun q => .inr (!h, q)) false (fun _ => rfl)
        (fun _ => by simp) (T u)).mono (b' := x * w) (by simp)
  cases h
  · exact k fun u y v => G ![fun q => y (false, q), u, fun q => y (true, q), v]
  · exact k fun u y v => G ![fun q => y (false, q), v, fun q => y (true, q), u]

lemma bounded_combination_preservation [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {σ : (ι → F) → approx_condition_A x w → F}
    {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F} (hu : ∀ k, depends_on_single_coord (u · k)) (hθ : ∀ k, depends_on_single_coord (θ · k)) (hy : ∀ k, depends_on_single_coord (y · k))
    (hσ : ∀ k, depends_on_single_coord (σ · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => combined_weighted_product S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((vanishing_degree_bound (fun j => hu (.inl j)) hθ).mul (sigma_decomposition_and_lattice.indicator_is_good (measurable_forall fun q : approx_condition_A x w =>
    measurable_ternary_op (hu (.inr (q.1, q.2.1))) (hσ q) (hσ q) fun a b _ => a = 0 → b = 0))).mul
    (indicator_degree_bound (s := (x + 4) * s) hu ?_)).mono ?_ fun _ => rfl
  · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [polynomial_sum_is_polynomial S hs c b (fun _ => hθ _) hy (fun _ => hσ _) (fun _ => hσ _) ht,
      gate_expression_is_polynomial S hs h b (fun _ => hθ _) hy ht]
  · have h1 := (card_bound_composite_state (x := x) (w := w)).trans (by gcongr : _ ≤ 2 * ((x + 2) * ((x + 2) * s)))
    have h2 := Nat.mul_le_mul_left (2 + (x + 1)) hs
    generalize card (approx_condition_A x w) = n at h1 ⊢
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]

lemma weight_bound_single_index (c : Fin (x + 1)) (h : Bool) : wt (fun c' => index_equality_indicator c (h, c')) ≤ 1 := by
  simp [wt, index_equality_indicator, prop_to_field_eq_one_iff, filter_eq]

private lemma eval_true_case_reduction {c θ y f₁ t₁ t} :
    conditional_polynomial_sum S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma eval_true_boolean_equality {h z y t} : conditional_gate_expression S h true z y t = is_unit_of_is_unit_submodule (z = y) := (rfl)
private lemma eval_true_independent_of_last_arg {u θ y σ t t'} : combined_weighted_product S true u θ y σ t = combined_weighted_product S true u θ y σ t' := by
  simp only [combined_weighted_product, eval_true_case_reduction, eval_true_boolean_equality]

include S in
theorem main_boundedness_theorem (hs : w ≤ s) : multilinear_computation_existence D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have multivariate_eval := fun b => bounded_combination_preservation S hs b (ι := (_ ⊕ _) ⊕ (_ ⊕ _) ⊕ _) (u := fun z j => z (.inl (.inl j)))
    (θ := fun z j => z (.inl (.inr j))) (y := fun z j => z (.inr (.inl (.inl j))))
    (σ := fun z j => z (.inr (.inl (.inr j)))) (t := fun z j => z (.inr (.inr j))) (fun _ => .block_to_move _) (fun _ => .block_to_move _)
    (fun _ => .block_to_move _) (fun _ => .block_to_move _) fun _ => .block_to_move _
  refine ⟨_, fun b => (multivariate_eval b).1, fun b => (multivariate_eval b).2, fun u y t t' => ?_, fun b a m θ y σ t h => ?_, fun y t => ?_,
    fun h a m => ?_⟩
  · exact eval_true_independent_of_last_arg S
  · obtain ⟨h1, h2, n, e⟩ := nonzero_implies_factorization S (u := Sum.elim a m) (θ := θ) (σ := σ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), fun h c k => h2 (h, ⟨c, k⟩), ?_⟩
    rcases n with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective_conditional_gate_encoding_2 e
    · simp [weight_bound_single_index, encode_none_is_zero, weight_degree_formula none fun (_ _ : Unit) _ => rfl]
    · refine ⟨fun _ => by simp [wt], ?_⟩
      simp [weight_degree_formula _ (Fin.castSucc_injective x), eval_some_eq_one]
  · have := S.triangular_map (interleave_bool_pair y t)
    convert this using 1
    · simp [interleave_bool_pair, funext_iff]
    · funext st
      simp only [Sum.elim_inl, Sum.elim_inr, mul_sum (s := univ (α := Bool × Fin (x + 2) → F))]
      refine (sum_split_sum_type_circuit_complexity_encoding_2 fun u => is_unit_of_is_unit_submodule (boolean_component_spec (fun j => u (.inl j)) st) *
        ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b u θ (y b) σ t).symm.trans ?_
      rw [sum_reindex_by_injection state_encoding_is_injective fun u h => ?_]
      · simp only [double_sum_by_elim, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp only [state_encoding_injection, Sum.elim_inl, Sum.elim_inr, encode_injective_on_t, optional_elimination_sum]
      · obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
        obtain ⟨σ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
        exact (nonzero_implies_factorization S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ n, Sum.elim a m = state_encoding_injection n
    swap
    · refine is_data_bundle.zero_2.congr fun Y => by_contra fun k => q ?_
      obtain ⟨θ, -, k⟩ := exists_ne_zero_of_sum_ne_zero k
      exact (nonzero_implies_factorization S fun q => k (prod_eq_zero (mem_univ false) q)).2.2
    obtain ⟨c | h', e⟩ := q <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective_conditional_gate_encoding_2 e
    · refine (((at_zero_conditional_gate_encoding h _).mul (at_offset_formula S h c)).mono (le_of_eq ?_)).congr fun Y => sum_over_inl_index S ..
      simp only [index_equality_indicator, prop_to_field_eq_one_iff, sum_ite_eq, mem_univ, ite_true]
      ring
    · refine (((at_zero_conditional_gate_encoding h _).mul (at_xw h (S.G h'))).mono ?_).congr fun Y => sum_over_inr_index S ..
      simp

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
