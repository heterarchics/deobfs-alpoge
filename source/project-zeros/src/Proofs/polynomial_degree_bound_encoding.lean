module
public import Proofs.approximation_circuit_encoding
public import Proofs.boolean_complexity_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}

abbrev tensor_decomposition_data (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (index_pair_type_circuit_complexity_encoding x w → F) → (index_pair_type_circuit_complexity_encoding c w → F) →
  (index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) → valuation_and_derivative_properties

def hat (P : tensor_decomposition_data x w) (c : Fin (x + 1)) (X : Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) : valuation_and_derivative_properties :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure degree_bound_structure (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s : ℕ) where
  P : tensor_decomposition_data x w
  G : Bool → (Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) → valuation_and_derivative_properties
  degree_bound_field : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F}
    {f : (ι → F) → index_pair_type_circuit_complexity_encoding c w → F} {t : (ι → F) → index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F},
    (∀ k, depends_on_single_coord (θ · k)) → (∀ k, depends_on_single_coord (X · k)) → (∀ k, depends_on_single_coord (f · k)) → (∀ k, depends_on_single_coord (t · k)) →
    sigma_decomposition_and_lattice D i s fun z => P c v (θ z) (X z) (f z) (t z)
  circuit_expressible : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → index_pair_type_circuit_complexity_encoding x w → F}, (∀ v k, depends_on_single_coord (X · v k)) → expressible_by_small_circuit s fun z => G b (X z)
  degree_bound_3 : ∀ b X, norm_from_origin D (G b X) ≤ 2 ^ (2 * s)
  partial_unit_update : ∀ X, smoothness_data_structure D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma degree_bound_structure.from_conditional_gate_encoding (S : degree_bound_structure D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → index_pair_type_circuit_complexity_encoding x w → F}
    (h : ∀ v k, depends_on_single_coord (X · v k)) : sigma_decomposition_and_lattice D i s fun z => S.G b (X z) :=
  ⟨S.circuit_expressible b h, fun z => ⟨(S.partial_unit_update (X z)).bounded_complexity_in_range (some b), S.degree_bound_3 b (X z)⟩⟩

lemma sum_extend_eq_sum_via_embedding {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → valuation_and_derivative_properties)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_extend_embedding_reindex]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : H y = 0
  · simp [hy]
  · rw [positive_eq_one (h y hy), one_mul]

lemma quadruple_sum_extend_eq {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → valuation_and_derivative_properties) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  refine (sum_extend_eq_sum_via_embedding e (fun a => ∑ b, ∑ c, ∑ d, H a b c d) fun a ha q hq => ?_).trans
    (sum_congr rfl fun a _ => ?_)
  · obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).1
  refine (sum_extend_eq_sum_via_embedding e (fun b => ∑ c, ∑ d, H _ b c d) fun b hb q hq => ?_).trans
    (sum_congr rfl fun b _ => ?_)
  · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hb
    obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
    exact ((h _ _ _ _ hd).1 q hq).2
  refine (sum_extend_eq_sum_via_embedding e' (fun c => ∑ d, H _ _ c d) fun c hc q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_extend_eq_sum_via_embedding e' _ fun d hd q hq => ((h _ _ _ _ hd).2 q hq).2)
  obtain ⟨d, -, hd⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact ((h _ _ _ _ hd).2 q hq).1

lemma fin4_sum_reindex_conditional_gate_encoding {α : Type} [Fintype α] (H : α → α → α → α → valuation_and_derivative_properties) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  let e : (Fin 4 → α) ≃ α × α × α × α :=
    ⟨fun u => (u 0, u 1, u 2, u 3), fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2],
      fun u => by ext i; fin_cases i <;> rfl, fun _ => rfl⟩
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def lo (c : Fin (x + 1)) : index_pair_type_circuit_complexity_encoding c w ↪ index_pair_type_circuit_complexity_encoding (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def hi_expand (c : Fin (x + 1)) : index_pair_type_circuit_complexity_encoding (x + 1 - c) w ↪ index_pair_type_circuit_complexity_encoding (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma lo_surjective_below_conditional_gate_encoding_3 {c : Fin (x + 1)} {q : index_pair_type_circuit_complexity_encoding (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q :=
  ⟨(⟨_, h⟩, q.2), rfl⟩
lemma surjective_above {c : Fin (x + 1)} {q : index_pair_type_circuit_complexity_encoding (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, hi_expand c a = q :=
  ⟨(⟨q.1.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (show (c : ℕ) + (q.1.1 - c) = q.1.1 by omega)) rfl⟩

lemma extend_compose_factorization {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, depends_on_single_coord (f · k)) (b) :
    depends_on_single_coord fun z => Function.extend e (f z) 0 b := by
  unfold Function.extend
  exact Comp.depends_on_single_coord.if_else_measurable (fun _ => hf _) fun _ => Comp.depends_on_single_coord.const 0

theorem implies_nonempty (h : gowers_sphere_energy_bounds D i p x w s) : Nonempty (degree_bound_structure D i p x w s) := by
  obtain ⟨A, G, hA, hG, submatrix_from_rows, h_gap_strict, -, hz, hT⟩ := h
  refine ⟨{
    P := fun c v θ X f t => A c v (Sum.elim θ (Sum.elim X fun q =>
      cond q.1 (Function.extend (hi_expand c) t 0 q.2) (Function.extend (lo c) f 0 q.2)))
    G := fun b X => G b fun q => X q.1 q.2
    degree_bound_field := fun {ι} [Nonempty ι] c v {θ X f t} hθ hX hf ht => sigma_decomposition_and_lattice.comp ⟨hA c v, submatrix_from_rows c v⟩ <| by
      rintro (k | k | ⟨_ | _, j⟩)
      · exact hθ k
      · exact hX k
      · exact extend_compose_factorization (lo c) hf j
      · exact extend_compose_factorization (hi_expand c) ht j
    circuit_expressible := fun {ι} b {X} hX => (hG b).comp fun q => hX q.1 q.2
    degree_bound_3 := fun b X => h_gap_strict b _
    partial_unit_update := fun X => ?_ }⟩
  refine (congrArg₂ (smoothness_data_structure D i p) (propext ?_) (funext ?_)).mpr (hT fun q => X q.1 q.2)
  · exact ⟨fun ⟨h₁, h₂⟩ => ⟨congrFun h₁, congrFun h₂⟩, fun ⟨h₁, h₂⟩ => ⟨funext h₁, funext h₂⟩⟩
  rintro (_ | b)
  · refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
    let H : (index_pair_type_circuit_complexity_encoding (x + 1) w → F) → (index_pair_type_circuit_complexity_encoding (x + 1) w → F) → (index_pair_type_circuit_complexity_encoding (x + 1) w → F) → (index_pair_type_circuit_complexity_encoding (x + 1) w → F) → valuation_and_derivative_properties :=
      fun a b t₀ t₁ =>
        A c 0 (Sum.elim θ (Sum.elim (X 0) fun q => cond q.1 (t₀ q.2) (a q.2))) *
        A c 1 (Sum.elim θ (Sum.elim (X 1) fun q => cond q.1 (t₁ q.2) (a q.2))) *
        A c 2 (Sum.elim θ (Sum.elim (X 2) fun q => cond q.1 (t₁ q.2) (b q.2))) *
        A c 3 (Sum.elim θ (Sum.elim (X 3) fun q => cond q.1 (t₀ q.2) (b q.2)))
    have hs : ∀ a b t₀ t₁, H a b t₀ t₁ ≠ 0 → (∀ q, (¬ ∃ r, lo c r = q) → a q = 0 ∧ b q = 0) ∧
        ∀ q, (¬ ∃ r, hi_expand c r = q) → t₀ q = 0 ∧ t₁ q = 0 := by
      intro a b t₀ t₁ hH
      have h₂ := left_ne_zero_of_mul hH
      have h₁ := left_ne_zero_of_mul h₂
      have h₀ := left_ne_zero_of_mul h₁
      replace h₁ := right_ne_zero_of_mul h₁
      replace h₂ := right_ne_zero_of_mul h₂
      have lo' : ∀ q : index_pair_type_circuit_complexity_encoding (x + 1) w, (¬ ∃ r, lo c r = q) → (q.1.1 < c.1 ↔ false = true) := fun q hq =>
        ⟨fun hl => (hq (lo_surjective_below_conditional_gate_encoding_3 hl)).elim, fun h => nomatch h⟩
      have hi' : ∀ q : index_pair_type_circuit_complexity_encoding (x + 1) w, (¬ ∃ r, hi_expand c r = q) → (q.1.1 < c.1 ↔ true = true) := fun q hq =>
        ⟨fun _ => rfl, fun _ => by_contra fun hn => hq (surjective_above hn)⟩
      exact ⟨fun q hq => ⟨hz c 0 _ h₀ false q (lo' q hq), hz c 2 _ h₂ false q (lo' q hq)⟩,
        fun q hq => ⟨hz c 0 _ h₀ true q (hi' q hq), hz c 1 _ h₁ true q (hi' q hq)⟩⟩
    refine ((quadruple_sum_extend_eq (lo c) (hi_expand c) H hs).symm.trans (fin4_sum_reindex_conditional_gate_encoding H).symm).trans
      (sum_congr rfl fun u _ => ?_)
    simp only [H, Fin.prod_univ_four]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact congrArg (A c _) (congrArg (Sum.elim θ) (congrArg (Sum.elim _)
        (funext fun ⟨b, j⟩ => by cases b <;> rfl)))
  · rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
