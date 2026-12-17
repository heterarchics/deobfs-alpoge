module
public import Proofs.field_encoding_weights
public import Proofs.polynomial_degree_bound_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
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
    (f₁ : index_pair_type_circuit_complexity_encoding c w → F) (t₁ : index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : valuation_and_derivative_properties :=
  cond b (S.P c 2 (fun k => θ ((), k)) y f₁ t₁) (∑ f₀, ∑ t₀, S.P c 0 (fun k => θ ((), k)) y f₀ t₀ *
    S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀)

def conditional_gate_expression (S : degree_bound_structure D i p x w s) (h b : Bool) (z y : index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : valuation_and_derivative_properties :=
  cond b (of_submodule (z = y)) (S.G h ![y, fun q => t (false, q), z, fun q => t (true, q)])

variable (S : degree_bound_structure D i p x w s)

lemma combinatorial_bound_with_aux_functions [Nonempty ι] (hs : w ≤ s) (c : Fin (x + 1)) (b : Bool) {θ : (ι → F) → Unit × Fin w → F}
    {y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {f₁ : (ι → F) → index_pair_type_circuit_complexity_encoding c w → F} {t₁ : (ι → F) → index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F}
    {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F} (hθ : ∀ k, depends_on_single_coord (θ · k)) (hy : ∀ k, depends_on_single_coord (y · k)) (hf : ∀ k, depends_on_single_coord (f₁ · k))
    (ht₁ : ∀ k, depends_on_single_coord (t₁ · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i ((x + 4) * s) fun u => conditional_polynomial_sum S c b (θ u) (y u) (f₁ u) (t₁ u) (t u) := by
  cases b
  · have hΨ : sigma_decomposition_and_lattice D i (s + s + s) fun v : (ι ⊕ index_pair_type_circuit_complexity_encoding c w) ⊕ index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F =>
        S.P c 0 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (y fun j => v (.inl (.inl j)))
          (fun q => v (.inl (.inr q))) (fun q => v (.inr q)) *
        S.P c 1 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (false, q))
          (fun q => v (.inl (.inr q))) (t₁ fun j => v (.inl (.inl j))) *
        S.P c 3 (fun k => θ (fun j => v (.inl (.inl j))) ((), k)) (fun q => t (fun j => v (.inl (.inl j))) (true, q))
          (f₁ fun j => v (.inl (.inl j))) (fun q => v (.inr q)) :=
      ((S.degree_bound_field c 0 (fun k => (hθ ((), k)).reindex_2 _) (fun k => (hy k).reindex_2 _) (fun q => depends_on_single_coord.block_to_move _) fun q => depends_on_single_coord.block_to_move _).mul
        (S.degree_bound_field c 1 (fun k => (hθ ((), k)).reindex_2 _) (fun k => (ht (false, k)).reindex_2 _) (fun q => depends_on_single_coord.block_to_move _)
          fun k => (ht₁ k).reindex_2 _)).mul
        (S.degree_bound_field c 3 (fun k => (hθ ((), k)).reindex_2 _) (fun k => (ht (true, k)).reindex_2 _) (fun k => (hf k).reindex_2 _)
          fun q => depends_on_single_coord.block_to_move _)
    refine hΨ.marginalize.marginalize.mono ?_ fun u => rfl
    simp only [index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]
    have : c * w + (x + 1 - c) * w = (x + 1) * w := by rw [← add_mul]; congr 1; omega
    nlinarith [Nat.mul_le_mul_left (x + 1) hs]
  · exact (S.degree_bound_field c 2 (fun k => hθ ((), k)) hy hf ht₁).mono (by nlinarith) fun u => rfl

lemma combine_z_y_t_bound (hs : w ≤ s) (h b : Bool) {z y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F}
    (hz : ∀ k, depends_on_single_coord (z · k)) (hy : ∀ k, depends_on_single_coord (y · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i ((x + 4) * s) fun u => conditional_gate_expression S h b (z u) (y u) (t u) := by
  cases b
  · refine (S.from_conditional_gate_encoding h (X := fun u => ![y u, fun q => t u (false, q), z u, fun q => t u (true, q)]) fun v k => ?_).mono
      (by nlinarith) fun u => rfl
    fin_cases v
    exacts [hy k, ht (false, k), hz k, ht (true, k)]
  · exact (sigma_decomposition_and_lattice.build_mf_scaled_t (equality_indicator_bound hz hy)).mono (by simp only [index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]; nlinarith) fun u => rfl

lemma sum_product_equals_hat_P (c : Fin (x + 1)) (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ θ, ∑ f₁, ∑ t₁, ∏ b, conditional_polynomial_sum S c b θ (y b) f₁ t₁ t = hat S.P c (interleave_bool_pair y t) := by
  simp only [hat, Fintype.prod_bool, conditional_polynomial_sum, Bool.cond_true, Bool.cond_false, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.uniqueProd (Fin w) Unit).arrowCongr (Equiv.refl F)) _ _ fun θ => ?_
  conv_lhs => enter [2, f₁]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  show _ = S.P c 0 (fun k => θ ((), k)) (y false) f₀ t₀ * S.P c 1 (fun k => θ ((), k)) (fun q => t (false, q)) f₀ t₁ *
    S.P c 2 (fun k => θ ((), k)) (y true) f₁ t₁ * S.P c 3 (fun k => θ ((), k)) (fun q => t (true, q)) f₁ t₀
  ring

lemma sum_product_equals_G (h : Bool) (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) :
    ∑ z, ∏ b, conditional_gate_expression S h b z (y b) t = S.G h (interleave_bool_pair y t) := by
  simp only [Fintype.prod_bool, conditional_gate_expression, Bool.cond_true, Bool.cond_false, indicator_delta_right]
  rfl

def mk_word (c : Fin (x + 1)) (h : Bool) : Fin (x + 2) := cond h ⟨c, by omega⟩ ⟨x + 1 - c, by omega⟩
def index_equality_indicator (c : Fin (x + 1)) (q : Bool × Fin (x + 2)) : F := of_submodule (mk_word c q.1 = q.2)
def vanishing_support_condition (m : Bool × Fin (x + 2) → F) (σ : approx_condition_A x w → F) : Prop := ∀ q : approx_condition_A x w, m (q.1, q.2.1) = 0 → σ q = 0
def embed_into_extended_index (c : Fin (x + 1)) (q : index_pair_type_circuit_complexity_encoding c w) : approx_condition_A x w := (true, ⟨mk_word c true, q⟩)
def pair_upper_half_state (c : Fin (x + 1)) (q : index_pair_type_circuit_complexity_encoding (x + 1 - c) w) : approx_condition_A x w := (false, ⟨mk_word c false, q⟩)

lemma sum_steps_eq_card (c : Fin (x + 1)) (H : (index_pair_type_circuit_complexity_encoding c w → F) → (index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) → valuation_and_derivative_properties) :
    ∑ σ : approx_condition_A x w → F, of_submodule (vanishing_support_condition (index_equality_indicator c) σ) * H (fun q => σ (embed_into_extended_index c q)) (fun q => σ (pair_upper_half_state c q)) =
      ∑ f, ∑ t, H f t := by
  have hp : (Sum.elim (embed_into_extended_index (w := w) c) (pair_upper_half_state c)).Injective := by
    rintro (k | k) (k' | k') e <;> simp_all [embed_into_extended_index, pair_upper_half_state] <;> exact eq_of_heq (Sigma.mk.inj e).2
  have key : ∀ σ : approx_condition_A x w → F,
      vanishing_support_condition (index_equality_indicator c) σ ↔ ∀ q, (¬ ∃ a, Sum.elim (embed_into_extended_index c) (pair_upper_half_state c) a = q) → σ q = 0 := by
    refine fun σ => forall_congr' fun q => imp_congr ?_ Iff.rfl
    rw [index_equality_indicator, prop_indicator_eq_zero_iff, not_iff_not]
    obtain ⟨h, c', k⟩ := q
    dsimp only
    constructor
    · rintro rfl
      cases h
      · exact ⟨.inr k, rfl⟩
      · exact ⟨.inl k, rfl⟩
    · rintro ⟨a | a, e⟩ <;> cases e <;> rfl
  calc _ = ∑ σ : approx_condition_A x w → F, of_submodule (∀ q, (¬ ∃ a, Sum.elim (embed_into_extended_index c) (pair_upper_half_state c) a = q) → σ q = 0) *
        (fun g : index_pair_type_circuit_complexity_encoding c w ⊕ index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q))
          fun a => σ (Sum.elim (embed_into_extended_index c) (pair_upper_half_state c) a) :=
        Finset.sum_congr rfl fun σ _ => by rw [prop_to_field_indicator_iff (key σ)]; rfl
    _ = ∑ g : index_pair_type_circuit_complexity_encoding c w ⊕ index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F, H (fun q => g (.inl q)) fun q => g (.inr q) := 
        sum_extend_by_default (0 : F) _ hp fun g : index_pair_type_circuit_complexity_encoding c w ⊕ index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F => H (fun q => g (.inl q)) fun q => g (.inr q)
    _ = _ := by rw [sum_split_sum_type_circuit_complexity_encoding_2]; rfl
lemma zero_split_sigma_identity (r : valuation_and_derivative_properties) : ∑ σ : approx_condition_A x w → F, of_submodule (vanishing_support_condition 0 σ) * r = r := by
  calc ∑ σ : approx_condition_A x w → F, of_submodule (vanishing_support_condition 0 σ) * r = ∑ σ : approx_condition_A x w → F, of_submodule (σ = 0) * r :=
        Finset.sum_congr rfl fun σ _ => by
          rw [prop_to_field_indicator_iff (show vanishing_support_condition 0 σ ↔ σ = 0 from ⟨fun h => funext fun q => h q rfl, fun h q _ => by simp [h]⟩)]
    _ = r := indicator_delta_right 0 fun _ => r
lemma card_sigma_bound_conditional_gate_encoding : card (approx_condition_A x w) ≤ 2 * ((x + 2) * ((x + 2) * w)) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  gcongr
  calc ∑ c : Fin (x + 2), card (index_pair_type_circuit_complexity_encoding c w) ≤ ∑ _c : Fin (x + 2), (x + 2) * w :=
        Finset.sum_le_sum fun c _ => by simp only [index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]; gcongr; exact c.2.le
    _ = _ := by simp

def state_encoding_injection : Fin (x + 1) ⊕ Bool → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F :=
  Sum.elim (fun c => Sum.elim (encode_pair_to_field none fun _ : Unit => Fin.last x) (index_equality_indicator c))
    fun h => Sum.elim (encode_pair_to_field (some h) Fin.castSucc) 0
lemma sum_elim_injective_conditional_gate_encoding_3 {A B : Type} {a a' : A → F} {b b' : B → F} (h : Sum.elim a b = Sum.elim a' b') : a = a' ∧ b = b' := ⟨funext fun q => congrFun h (.inl q), funext fun q => congrFun h (.inr q)⟩
lemma injective_conditional_gate_encoding : (state_encoding_injection (x := x)).Injective := by
  rintro (c | h) (c' | h') e <;> simp only [state_encoding_injection, Sum.elim_inl, Sum.elim_inr] at e <;> obtain ⟨e1, e2⟩ := sum_elim_injective_conditional_gate_encoding_3 e
  · have h1 := congrFun e2 (true, mk_word c true)
    simp only [index_equality_indicator, prop_to_field_indicator_true] at h1
    have h2 := prop_indicator_eq_one_iff.1 h1.symm
    simp only [mk_word, Bool.cond_true, Fin.mk.injEq] at h2
    exact congrArg Sum.inl (Fin.ext h2.symm)
  · exact absurd (pair_first_component_injective e1) (by simp)
  · exact absurd (pair_first_component_injective e1) (by simp)
  · exact congrArg Sum.inr (Option.some_injective _ (pair_first_component_injective e1))

def combined_weighted_product (b : Bool) (u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F) (θ : (Bool ⊕ Fin (x + 1)) × Fin w → F)
    (y : index_pair_type_circuit_complexity_encoding x w → F) (σ : approx_condition_A x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F) : valuation_and_derivative_properties :=
  of_submodule (vanishing_condition_conditional_gate_encoding (fun j => u (.inl j)) θ) * of_submodule (vanishing_support_condition (fun j => u (.inr j)) σ) * matrix_selector state_encoding_injection u
    (Sum.elim (fun c => conditional_polynomial_sum S c b (restrict_theta_to_j (fun _ => Fin.last x) θ) y (fun q => σ (embed_into_extended_index c q)) (fun q => σ (pair_upper_half_state c q)) t)
      fun h => conditional_gate_expression S h b (restrict_theta_to_j Fin.castSucc θ) y t)

lemma nonzero_decomposition_conditional_gate_encoding {b u θ y σ t} (h : combined_weighted_product S b u θ y σ t ≠ 0) :
    vanishing_condition_conditional_gate_encoding (fun j => u (.inl j)) θ ∧ vanishing_support_condition (fun j => u (.inr j)) σ ∧ ∃ m, u = state_encoding_injection m := by
  unfold combined_weighted_product at h
  exact ⟨prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul (left_ne_zero_of_mul h)), prop_to_field_indicator_nonzero_implies_true (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    nonzero_implies_power (right_ne_zero_of_mul h)⟩

variable (y : Bool → index_pair_type_circuit_complexity_encoding x w → F) (σ : Bool → approx_condition_A x w → F) (t : Bool × index_pair_type_circuit_complexity_encoding x w → F)
lemma inl_case_factorization (c) : ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inl c)) θ (y b) (σ b) t =
    (∏ b, of_submodule (vanishing_support_condition (index_equality_indicator c) (σ b))) *
      ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (y b) (fun q => σ b (embed_into_extended_index c q)) (fun q => σ b (pair_upper_half_state c q)) t := by
  have he : (fun _ : Unit => Fin.last x).Injective := fun _ _ _ => rfl
  rw [← pair_sum_identity (w := w) none he fun z => ∏ b, conditional_polynomial_sum S c b z (y b) (fun q => σ b (embed_into_extended_index c q)) (fun q => σ b (pair_upper_half_state c q)) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, combined_weighted_product S b (state_encoding_injection (.inl c)) θ (y b) (σ b) t = of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field none fun _ : Unit => Fin.last x) θ) *
      of_submodule (vanishing_support_condition (index_equality_indicator c) (σ b)) *
        conditional_polynomial_sum S c b (restrict_theta_to_j (fun _ => Fin.last x) θ) (y b) (fun q => σ b (embed_into_extended_index c q)) (fun q => σ b (pair_upper_half_state c q)) t := by
    intro b; rw [combined_weighted_product, indicator_sum_at_image injective_conditional_gate_encoding]; rfl
  have left_kernel_of_one_minus_eps : (of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field none fun _ : Unit => Fin.last x) θ) : valuation_and_derivative_properties) =
      of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field none fun _ : Unit => Fin.last x) θ) * of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field none fun _ : Unit => Fin.last x) θ) := by
    rw [prop_to_field_indicator_mul, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [left_kernel_of_one_minus_eps]
  ring
lemma inr_case_factorization (h) : ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inr h)) θ (y b) (σ b) t =
    (∏ b, of_submodule (vanishing_support_condition 0 (σ b))) * S.G h (interleave_bool_pair y t) := by
  rw [← sum_product_equals_G, ← pair_sum_identity (w := w) (some h) (Fin.castSucc_injective x) fun z => ∏ b, conditional_gate_expression S h b z (y b) t,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  have e : ∀ b, combined_weighted_product S b (state_encoding_injection (.inr h)) θ (y b) (σ b) t = of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) Fin.castSucc) θ) *
      of_submodule (vanishing_support_condition 0 (σ b)) * conditional_gate_expression S h b (restrict_theta_to_j Fin.castSucc θ) (y b) t := by
    intro b; rw [combined_weighted_product, indicator_sum_at_image injective_conditional_gate_encoding]; rfl
  have left_kernel_of_one_minus_eps : (of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) Fin.castSucc) θ) : valuation_and_derivative_properties) =
      of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) Fin.castSucc) θ) * of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) Fin.castSucc) θ) := by
    rw [prop_to_field_indicator_mul, and_self]
  simp only [e, Fintype.prod_bool]
  conv_rhs => rw [left_kernel_of_one_minus_eps]
  ring

lemma full_elim_evaluation (m) : ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b (state_encoding_injection m) θ (y b) σ t =
    m.elim (hat S.P · (interleave_bool_pair y t)) (S.G · (interleave_bool_pair y t)) := by
  rw [Finset.sum_comm]
  rcases m with c | h
  · have e : ∀ σ₀ : approx_condition_A x w → F, ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inl c)) θ (y b) σ₀ t = of_submodule (vanishing_support_condition (index_equality_indicator c) σ₀) *
        ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (y b) (fun q => σ₀ (embed_into_extended_index c q)) (fun q => σ₀ (pair_upper_half_state c q)) t := fun σ₀ => by
      rw [inl_case_factorization S y (fun _ => σ₀) t c, Fintype.prod_bool, prop_to_field_indicator_mul, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, sum_steps_eq_card c fun f t₁ => ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (y b) f t₁ t,
      Sum.elim_inl, ← sum_product_equals_hat_P]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · have e : ∀ σ₀ : approx_condition_A x w → F, ∑ θ, ∏ b, combined_weighted_product S b (state_encoding_injection (.inr h)) θ (y b) σ₀ t =
        of_submodule (vanishing_support_condition 0 σ₀) * S.G h (interleave_bool_pair y t) := fun σ₀ => by
      rw [inr_case_factorization S y (fun _ => σ₀) t h, Fintype.prod_bool, prop_to_field_indicator_mul, and_self]
    rw [Finset.sum_congr rfl fun σ₀ _ => e σ₀, zero_split_sigma_identity, Sum.elim_inr]

abbrev parity_check_function (x w : ℕ) (h : Bool) : Bool × (index_pair_type_circuit_complexity_encoding x w ⊕ approx_condition_A x w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x w → Bool :=
  Sum.elim (fun q => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h) fun q => q.1 == h

lemma zero_case_conditional_gate_encoding (h : Bool) (m : Bool × Fin (x + 2) → F) :
    main_sieve_estimate (parity_check_function x w h) 0 fun Y => ∏ b, of_submodule (vanishing_support_condition m fun q => Y (.inl (b, .inr q))) := by
  refine (main_sieve_estimate.prod_finite (b := fun _ => 0) fun b => ?_).mono (by simp)
  refine main_sieve_estimate.congr ((main_sieve_estimate.prod_finite (b := fun _ => 0) fun q : approx_condition_A x w =>
    main_sieve_estimate.depends_on (T := fun Y => of_submodule (m (q.1, q.2.1) = 0 → Y (.inl (b, .inr q)) = 0))
      (parity_check_function x w h (.inl (b, .inr q))) fun Y Y' e => by simp only [e _ rfl]).mono (by simp)) fun Y => ?_
  rw [indicator_prod_eq_forall]; rfl

lemma nonzero_offset (h : Bool) (c : Fin (x + 1)) : main_sieve_estimate (parity_check_function x w h) ((x + 1 - mk_word c h) * w + w) fun Y =>
    ∑ θ, ∏ b, conditional_polynomial_sum S c b θ (fun q => Y (.inl (b, .inl q))) (fun q => Y (.inl (b, .inr (embed_into_extended_index c q))))
      (fun q => Y (.inl (b, .inr (pair_upper_half_state c q)))) fun q => Y (.inr q) := by
  refine (sd_add_card_bound (b := (↑x + 1 - ↑↑(mk_word c h)) * ↑w) fun θ => ?_).mono (by simp)
  have B := sd_zero_three_restriction (sd := parity_check_function x w h) (fun q => .inl (true, .inl q)) (fun q => .inl (true, .inr (embed_into_extended_index c q)))
    (fun q => .inl (true, .inr (pair_upper_half_state c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    fun a b d => S.P c 2 (fun k => θ ((), k)) a b d
  cases h
  · have A := fun f₀ : index_pair_type_circuit_complexity_encoding c w → F =>
      (sd_zero_two_restriction (sd := parity_check_function x w false) (fun q => .inr (false, q)) (fun q => .inl (false, .inr (pair_upper_half_state c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 1 (fun k => θ ((), k)) a f₀ d).mul
      (sd_zero_three_restriction (sd := parity_check_function x w false) (fun q => .inl (false, .inl q)) (fun q => .inr (true, q))
        (fun q => .inl (false, .inr (embed_into_extended_index c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ t₀ : index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 3 (fun k => θ ((), k)) b d t₀)
    refine main_sieve_estimate.congr (((sd_add_card_bound A).mul B).mono ?_) fun Y => ?_
    · simp only [mk_word, Bool.cond_false, index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, conditional_polynomial_sum, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring
  · have A := fun t₀ : index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F =>
      (sd_zero_two_restriction (sd := parity_check_function x w true) (fun q => .inr (true, q)) (fun q => .inl (false, .inr (embed_into_extended_index c q))) true
        (fun _ => rfl) (fun _ => rfl) fun a d => S.P c 3 (fun k => θ ((), k)) a d t₀).mul
      (sd_zero_three_restriction (sd := parity_check_function x w true) (fun q => .inl (false, .inl q)) (fun q => .inr (false, q))
        (fun q => .inl (false, .inr (pair_upper_half_state c q))) false (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        fun a b d => ∑ f₀ : index_pair_type_circuit_complexity_encoding c w → F, S.P c 0 (fun k => θ ((), k)) a f₀ t₀ * S.P c 1 (fun k => θ ((), k)) b f₀ d)
    refine main_sieve_estimate.congr (((sd_add_card_bound A).mul B).mono ?_) fun Y => ?_
    · simp only [mk_word, Bool.cond_true, index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub (show (c : ℕ) ≤ x + 1 by omega)]
      exact le_of_eq (by ring)
    · simp only [Fintype.prod_bool, conditional_polynomial_sum, Bool.cond_true, Bool.cond_false, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun t₀ _ => by ring

lemma x_offset (h : Bool) (G : (Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) → valuation_and_derivative_properties) : main_sieve_estimate (parity_check_function x w h) (x * w) fun Y =>
    G (interleave_bool_pair (fun b q => Y (.inl (b, .inl q))) fun q => Y (.inr q)) := by
  refine (main_sieve_estimate.congr (sd_card_restriction (T := fun u Y => G (interleave_bool_pair (fun b q => Y (.inl (b, .inl q)))
      fun q => if q.1 = h then u q.2 else Y (.inr q))) (fun q : index_pair_type_circuit_complexity_encoding x w => .inr (h, q)) true (by simp [parity_check_function])
      fun u => main_sieve_estimate.depends_on false fun Y Y' e => ?_) fun Y => ?_).mono (by simp [index_pair_type_circuit_complexity_encoding])
  · have e1 : (fun b q => Y (.inl (b, .inl q))) = fun b q => Y' (.inl (b, .inl q)) :=
      funext₂ fun b q => e _ rfl
    have e2 : (fun q : Bool × index_pair_type_circuit_complexity_encoding x w => if q.1 = h then u q.2 else Y (.inr q)) =
        fun q => if q.1 = h then u q.2 else Y' (.inr q) :=
      funext fun q => by
        by_cases hq : q.1 = h
        · simp [hq]
        · simp only [hq, ↓reduceIte]; exact e _ (by simp [parity_check_function, hq])
    simp only [e1, e2]
  · congr 2
    funext q
    split_ifs with hq
    · subst hq; rfl
    · rfl

lemma main_degree_bound_conditional_gate_encoding [Nonempty ι] (hs : w ≤ s) (b : Bool) {u : (ι → F) → (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F}
    {θ : (ι → F) → (Bool ⊕ Fin (x + 1)) × Fin w → F} {y : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F} {σ : (ι → F) → approx_condition_A x w → F}
    {t : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x w → F} (hu : ∀ k, depends_on_single_coord (u · k)) (hθ : ∀ k, depends_on_single_coord (θ · k)) (hy : ∀ k, depends_on_single_coord (y · k))
    (hσ : ∀ k, depends_on_single_coord (σ · k)) (ht : ∀ k, depends_on_single_coord (t · k)) :
    sigma_decomposition_and_lattice D i (1000 * (x + 2) ^ 2 * (s + 1)) fun z => combined_weighted_product S b (u z) (θ z) (y z) (σ z) (t z) := by
  refine (((indicator_composition_bound (a := fun z j => u z (.inl j)) (fun k => hu _) hθ).mul
    (sigma_decomposition_and_lattice.build_mf_scaled_t (universal_quantifier_measure_bound fun q : approx_condition_A x w => measurable_ternary_op (hu (.inr (q.1, q.2.1))) (hσ q) (hu (.inr (q.1, q.2.1)))
      fun a b _ => a = 0 → b = 0))).mul (degree_bound_composite (s := (x + 4) * s) (global_mask := state_encoding_injection) hu fun m => ?_)).mono ?_ fun z => rfl
  · rcases m with c | h
    · exact combinatorial_bound_with_aux_functions S hs c b (fun k => hθ (.inr (Fin.last x), k.2)) hy (fun k => hσ _) (fun k => hσ _) ht
    · exact combine_z_y_t_bound S hs h b (fun k => hθ (.inr k.1.castSucc, k.2)) hy ht
  · have := card_sigma_bound_conditional_gate_encoding (x := x) (w := w)
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at this ⊢
    generalize Fintype.card ((c : Fin (x + 2)) × index_pair_type_circuit_complexity_encoding c w) = K at this ⊢
    nlinarith [Nat.mul_le_mul_left ((x + 2) * (x + 2)) hs, Nat.mul_le_mul_left (x + 3) hs, Nat.zero_le (x * x * s),
      Nat.zero_le (x * s), Nat.zero_le (x * x)]

lemma weight_bound_of_pairing (c : Fin (x + 1)) (h : Bool) : wt (fun c' => index_equality_indicator c (h, c')) ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, index_equality_indicator, prop_indicator_eq_one_iff] at ha hb
  exact ha.symm.trans hb

private lemma eval_true_case_reduction {c θ y f₁ t₁ t} :
    conditional_polynomial_sum S c true θ y f₁ t₁ t = S.P c 2 (fun k => θ ((), k)) y f₁ t₁ := (rfl)
private lemma eval_true_boolean_equality {h z y t} : conditional_gate_expression S h true z y t = of_submodule (z = y) := (rfl)
private lemma eval_true_independent_of_last_arg {u θ y σ t t'} : combined_weighted_product S true u θ y σ t = combined_weighted_product S true u θ y σ t' := by
  simp only [combined_weighted_product, eval_true_case_reduction, eval_true_boolean_equality]

include S in
theorem main_existence_bound_conditional_gate_encoding (hs : w ≤ s) : multilinear_computation_existence D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have G : ∀ b, sigma_decomposition_and_lattice D i (1000 * (x + 2) ^ 2 * (s + 1)) fun v : (((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕
      (Bool ⊕ Fin (x + 1)) × Fin w) ⊕ (index_pair_type_circuit_complexity_encoding x w ⊕ approx_condition_A x w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x w → F =>
      combined_weighted_product S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
        (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)) :=
    fun b => main_degree_bound_conditional_gate_encoding S hs b (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _) (fun _ => depends_on_single_coord.block_to_move _)
      fun _ => depends_on_single_coord.block_to_move _
  refine ⟨fun b v => combined_weighted_product S b (fun j => v (.inl (.inl j))) (fun j => v (.inl (.inr j))) (fun q => v (.inr (.inl (.inl q))))
    (fun q => v (.inr (.inl (.inr q)))) fun q => v (.inr (.inr q)), fun b => (G b).1, fun b v => (G b).2 v,
    fun u y t t' => eval_true_independent_of_last_arg S, fun b a m θ y σ t hA => ?_, fun y t => ?_, fun h a m => ?_⟩
  · change combined_weighted_product S b (Sum.elim a m) θ y σ t ≠ 0 at hA
    obtain ⟨left_kernel_of_one_minus_eps, hD, deg_lex_monomial_order, hmo⟩ := nonzero_decomposition_conditional_gate_encoding S hA
    refine ⟨fun j k hj => left_kernel_of_one_minus_eps (j, k) (.inl hj), fun h c k hm => hD (h, ⟨c, k⟩) hm, ?_⟩
    rcases deg_lex_monomial_order with c | h <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective_conditional_gate_encoding_3 hmo
    · exact ⟨weight_bound_of_pairing c, by rw [pair_none_weight_zero]; omega, by rw [pair_type_weight_formula none (fun _ _ _ => rfl), pair_none_weight_zero]; simp⟩
    · exact ⟨fun _ => by simp [wt], by rw [pair_some_weight_one], by rw [pair_type_weight_formula (some h) (Fin.castSucc_injective x), pair_some_weight_one]; simp⟩
  · have hI : (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) ↔ (interleave_bool_pair y t 0 = interleave_bool_pair y t 2 ∧ interleave_bool_pair y t 1 = interleave_bool_pair y t 3) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, funext h2⟩, fun ⟨h1, h2⟩ => ⟨h1, congrFun h2⟩⟩
    rw [propext hI]
    refine (congrArg (smoothness_data_structure D i p _) (funext fun st => ?_)).mpr (S.partial_unit_update (interleave_bool_pair y t))
    calc _ = ∑ a, ∑ m, of_submodule (boolean_component_spec a st) * ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b (Sum.elim a m) θ (y b) σ t :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; rfl
      _ = ∑ u : (Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2) → F,
          of_submodule (boolean_component_spec (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b u θ (y b) σ t :=
          (sum_split_sum_type_circuit_complexity_encoding_2 fun u => of_submodule (boolean_component_spec (fun j => u (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b u θ (y b) σ t).symm
      _ = ∑ deg_lex_monomial_order, of_submodule (boolean_component_spec (fun j => state_encoding_injection deg_lex_monomial_order (.inl j)) st) * ∑ θ, ∑ σ, ∏ b, combined_weighted_product S b (state_encoding_injection deg_lex_monomial_order) θ (y b) σ t :=
          sum_reindex_injective injective_conditional_gate_encoding fun u hu => by
            obtain ⟨θ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
            obtain ⟨σ, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
            obtain ⟨-, -, deg_lex_monomial_order, hmo⟩ := nonzero_decomposition_conditional_gate_encoding S (Finset.prod_ne_zero_iff.1 h2 true (Finset.mem_univ _))
            exact ⟨deg_lex_monomial_order, hmo⟩
      _ = ∑ c, of_submodule (none = st) * hat S.P c (interleave_bool_pair y t) + ∑ h, of_submodule (some h = st) * S.G h (interleave_bool_pair y t) := by
          rw [Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            rw [full_elim_evaluation]
            exact congrArg (· * _) (prop_to_field_indicator_iff (pair_eq_iff_conditional_gate_encoding (t := none) (e := fun _ : Unit => Fin.last x)))
          · refine Finset.sum_congr rfl fun h _ => ?_
            rw [full_elim_evaluation]
            exact congrArg (· * _) (prop_to_field_indicator_iff (pair_eq_iff_conditional_gate_encoding (t := some h) (e := Fin.castSucc)))
      _ = _ := sum_indicator_lemma st _ _
  · by_cases hu : ∃ deg_lex_monomial_order, Sum.elim a m = state_encoding_injection deg_lex_monomial_order
    · obtain ⟨c | h', hmo⟩ := hu <;> obtain ⟨rfl, rfl⟩ := sum_elim_injective_conditional_gate_encoding_3 hmo
      · refine main_sieve_estimate.congr (((zero_case_conditional_gate_encoding h (index_equality_indicator c)).mul (nonzero_offset S h c)).mono ?_) fun Y =>
          inl_case_factorization S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) c
        have e : (∑ c' : Fin (x + 2), if index_equality_indicator c (h, c') = 1 then ((c' : ℕ) * w : ℝ) else 0) = (mk_word c h : ℕ) * w := by
          simp only [index_equality_indicator, prop_indicator_eq_one_iff]
          rw [Finset.sum_ite_eq]
          simp
        rw [e]
        exact le_of_eq (by ring)
      · refine main_sieve_estimate.congr (((zero_case_conditional_gate_encoding h 0).mul (x_offset h (S.G h'))).mono ?_) fun Y =>
          inr_case_factorization S (fun b q => Y (.inl (b, .inl q))) (fun b q => Y (.inl (b, .inr q))) (fun q => Y (.inr q)) h'
        simp
    · refine main_sieve_estimate.congr main_sieve_estimate.zero_2 fun Y => Finset.sum_eq_zero fun θ _ => Finset.prod_eq_zero (Finset.mem_univ true) ?_
      by_contra kernel_nonzero_2
      exact hu (nonzero_decomposition_conditional_gate_encoding S kernel_nonzero_2).2.2

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
