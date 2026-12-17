import Proofs.computable_ring_ops
import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.theta_kernel_existence
import Proofs.padic_computable_family

namespace galois_stabilizer_arithmetic

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def primrec_fst_of_tuple {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem list_append_stream_empty_list {Ω : Type} (v : ℕ → Ω) : primrec_fst_of_tuple [] v = v := by
  funext i; simp [primrec_fst_of_tuple]

theorem list_append_stream_cons {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    primrec_fst_of_tuple (x :: w) v = fun i => Nat.casesOn i x (primrec_fst_of_tuple w v) := by
  funext i; cases i <;> simp [primrec_fst_of_tuple]

theorem list_append_stream_within_bounds {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    primrec_fst_of_tuple w v i = w[i] := by
  simp [primrec_fst_of_tuple, h]

theorem list_append_stream_beyond_length {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    primrec_fst_of_tuple w v (n + i) = v i := by
  subst h; simp [primrec_fst_of_tuple]

theorem arith_formula_definable.primcodable_congr_number_field_discriminant_height_bounds (h : arith_formula_definable P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    arith_formula_definable Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem arith_formula_definable.holds_for_neg (h : arith_formula_definable P) : arith_formula_definable fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.holds_for_and (h : arith_formula_definable P) (h' : arith_formula_definable Q) :
    arith_formula_definable fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 hφ hψ),
    fun a p _ v => by simp only [h, h', arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.comp {B : Type} [Primcodable B] (h : arith_formula_definable P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    arith_formula_definable fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .multi_poly_index_map (l b) (φ (g b)),
    prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 6) (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (prime_ideal_containment_set.computable_encode_computable_function_closure_5 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, arith_formula.truncation_cone_approximation]⟩

theorem arith_formula_definable.index {B : Type} [Primcodable B] (h : arith_formula_definable P) {g : B → A}
    (hg : Computable g) : arith_formula_definable fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem arith_formula_definable.const {q : A → Prop} (hq : ComputablePred q) :
    arith_formula_definable fun a _ _ _ => q a := by
  classical
  exact ((computably_representable.computable_if_computable_function_closure_5 hq computably_representable.zero_2 computably_representable.one_2).eq computably_representable.zero_2).primcodable_congr_number_field_discriminant_height_bounds fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem iterate_shift_iff_exists_list (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : arith_formula) (v : ℕ → PadicAlgCl p) :
    (arith_formula.ex^[n] φ).truncation_cone_approximation p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.truncation_cone_approximation p (primrec_fst_of_tuple w v) := by
  induction n generalizing φ with
  | zero => simp [list_append_stream_empty_list]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [list_append_stream_cons]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [list_append_stream_cons] at hx⟩

theorem arith_formula_definable.computable_exists_list_shift (h : arith_formula_definable P) {n : A → ℕ} (hn : Computable n) :
    arith_formula_definable fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (primrec_fst_of_tuple w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => arith_formula.ex^[n a] (φ a), (prime_ideal_containment_set.iterate (h := fun _ c => Nat.pair 5 c)
    (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, iterate_shift_iff_exists_list]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, arith_formula.arith_term_encode]

theorem arith_formula_definable.computable_forall_list {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : arith_formula_definable R)
    {l : A → List B} (hl : Computable l) :
    arith_formula_definable fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (prime_ideal_containment_set.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).arith_term_encode s))
      (s := fun _ => (arith_formula.eq (.nat 0) (.nat 0)).arith_term_encode)
      (prime_ideal_containment_set.computable_pair_computable_function_closure_2 (Computable.const 4) (prime_ideal_containment_set.computable_pair_computable_function_closure_2
        (hφ.comp (Computable.fst.pair (prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd))) (prime_ideal_containment_set.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [arith_formula.truncation_cone_approximation]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem arith_formula_definable.computable_pred_from_encoding [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] {e : valuation_transfer_main} (he : computable_ring_with_prime_decomposition e) (h : arith_formula_definable P) :
    ComputablePred fun x : A × ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 he.sat (g := fun x : A × ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic => ((x.2.1, (φ x.1).arith_term_encode), x.2.2))
    (((prime_ideal_containment_set.computable_fst_computable_function_closure_5 Computable.snd).pair (hφ.comp Computable.fst)).pair (prime_ideal_containment_set.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (arith_formula.injective_key_galois_stabilizer_arithmetic_3 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end galois_stabilizer_arithmetic
