module

public import Proofs.approximation_circuit_encoding
public import Proofs.good_function_indicator

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val] {D i x w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding}

abbrev tensor_decomposition_data (x w : ℕ) := (c : Fin (x + 1)) → Fin 4 → (Fin w → F) → (index_pair_type_circuit_complexity_encoding x w → F) → (index_pair_type_circuit_complexity_encoding c w → F) →
  (index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F) → nnreal_weighted_index

def hat (P : tensor_decomposition_data x w) (c : Fin (x + 1)) (X : Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) : nnreal_weighted_index :=
  ∑ θ, ∑ f₀, ∑ f₁, ∑ t₀, ∑ t₁,
    P c 0 θ (X 0) f₀ t₀ * P c 1 θ (X 1) f₀ t₁ * P c 2 θ (X 2) f₁ t₁ * P c 3 θ (X 3) f₁ t₀

structure degree_bound_structure (D i : ℕ) (p : parameter_tuple_circuit_complexity_encoding) (x w s : ℕ) where
  P : tensor_decomposition_data x w
  G : Bool → (Fin 4 → index_pair_type_circuit_complexity_encoding x w → F) → nnreal_weighted_index
  degree_bound_field : ∀ {ι : Type} [Nonempty ι] (c : Fin (x + 1)) v {θ : (ι → F) → Fin w → F} {X : (ι → F) → index_pair_type_circuit_complexity_encoding x w → F}
    {f : (ι → F) → index_pair_type_circuit_complexity_encoding c w → F} {t : (ι → F) → index_pair_type_circuit_complexity_encoding (x + 1 - c) w → F},
    (∀ k, depends_on_single_coord (θ · k)) → (∀ k, depends_on_single_coord (X · k)) → (∀ k, depends_on_single_coord (f · k)) → (∀ k, depends_on_single_coord (t · k)) →
    sigma_decomposition_and_lattice D i s fun z => P c v (θ z) (X z) (f z) (t z)
  circuit_expressible : ∀ {ι : Type} b {X : (ι → F) → Fin 4 → index_pair_type_circuit_complexity_encoding x w → F}, (∀ v k, depends_on_single_coord (X · v k)) → expressible_by_small_circuit s fun z => G b (X z)
  degree_bound_8 : ∀ b X, norm_from_origin D (G b X) ≤ 2 ^ (2 * s)
  triangular_map : ∀ X, derivation_on_polynomial_ring D i p (X 0 = X 2 ∧ X 1 = X 3) fun st => st.elim (∑ c, hat P c X) (G · X)

lemma degree_bound_structure.degree_bound_G (S : degree_bound_structure D i p x w s) {ι : Type} (b) {X : (ι → F) → Fin 4 → index_pair_type_circuit_complexity_encoding x w → F}
    (h : ∀ v k, depends_on_single_coord (X · v k)) : sigma_decomposition_and_lattice D i s fun z => S.G b (X z) :=
  ⟨S.circuit_expressible b h, fun z => ⟨(S.triangular_map (X z)).poly_range_in_domain (some b), S.degree_bound_8 ..⟩⟩

lemma sum_extend_embedding {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → nnreal_weighted_index)
    (h : ∀ y, H y ≠ 0 → ∀ q, (¬ ∃ a, e a = q) → y q = 0) : ∑ y, H y = ∑ y, H (Function.extend e y 0) := by
  rw [← sum_reindex_via_embedding]
  refine sum_congr rfl fun y _ => ?_
  by_cases q : H y = 0
  · simp [q]
  · rw [indicator_of_true (h y q), one_mul]

lemma sum_extend_embedding_four_arg {A A' B : Type} [Fintype A] [Fintype A'] [Fintype B] (e : A ↪ B) (e' : A' ↪ B)
    (H : (B → F) → (B → F) → (B → F) → (B → F) → nnreal_weighted_index) (h : ∀ a b c d, H a b c d ≠ 0 →
      (∀ q, (¬ ∃ a, e a = q) → a q = 0 ∧ b q = 0) ∧ ∀ q, (¬ ∃ a, e' a = q) → c q = 0 ∧ d q = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, H a b c d = ∑ a, ∑ b, ∑ c, ∑ d, H (Function.extend e a 0) (Function.extend e b 0)
      (Function.extend e' c 0) (Function.extend e' d 0) := by
  have ex : ∀ {f : (B → F) → nnreal_weighted_index}, ∑ y, f y ≠ 0 → ∃ y, f y ≠ 0 := fun h =>
    (exists_ne_zero_of_sum_ne_zero h).imp fun _ => And.right
  refine (sum_extend_embedding e _ fun a k q hq => ?_).trans (sum_congr rfl fun a _ => (sum_extend_embedding e _ fun b k q hq => ?_).trans
    (sum_congr rfl fun b _ => (sum_extend_embedding e' _ fun c k q hq => ?_).trans
    (sum_congr rfl fun c _ => sum_extend_embedding e' _ fun d k q hq => ((h _ _ _ _ k).2 q hq).2)))
  · obtain ⟨b, k⟩ := ex k; obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).1
  · obtain ⟨c, k⟩ := ex k; obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).1 q hq).2
  · obtain ⟨d, k⟩ := ex k
    exact ((h _ _ _ _ k).2 q hq).1

lemma sum_fin4_expand {α : Type} [Fintype α] (H : α → α → α → α → nnreal_weighted_index) :
    ∑ u : Fin 4 → α, H (u 0) (u 1) (u 2) (u 3) = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2, u 3), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2],
    fun u => by ext j : 1; fin_cases j <;> rfl, fun _ => rfl⟩ _ _ fun _ => rfl

def lo (c : Fin (x + 1)) : index_pair_type_circuit_complexity_encoding c w ↪ index_pair_type_circuit_complexity_encoding (x + 1) w :=
  (Fin.castLEEmb c.2.le).prodMap (.refl _)
def hi_embedding (c : Fin (x + 1)) : index_pair_type_circuit_complexity_encoding (x + 1 - c) w ↪ index_pair_type_circuit_complexity_encoding (x + 1) w :=
  ⟨fun q => (⟨c + q.1, by omega⟩, q.2), fun q q' h => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2⟩
lemma lo_surjective_below_conditional_gate_encoding_2 {c : Fin (x + 1)} {q : index_pair_type_circuit_complexity_encoding (x + 1) w} (h : q.1.1 < c.1) : ∃ a, lo c a = q := ⟨(⟨q.1, h⟩, q.2), rfl⟩
lemma hi_surjective_above {c : Fin (x + 1)} {q : index_pair_type_circuit_complexity_encoding (x + 1) w} (h : ¬ q.1.1 < c.1) : ∃ a, hi_embedding c a = q :=
  ⟨(⟨q.1 - c, by omega⟩, q.2), Prod.ext (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h))) rfl⟩

lemma extend_preserves_finite_rank {α β ι : Type} [Nonempty ι] (e : α → β) {f : (ι → F) → α → F} (hf : ∀ k, depends_on_single_coord (f · k)) (b) :
    depends_on_single_coord fun z => Function.extend e (f z) 0 b := depends_on_single_coord.depends_on_single_coord_if (fun _ => hf _) fun _ => .const _

theorem existence_implies_nonempty (h : gowers_sphere_energy_bounds D i p x w s) : Nonempty (degree_bound_structure D i p x w s) := by
  obtain ⟨A, G, hA, hG, norm_sup, norm_squared_bound, -, supp, triangular_map⟩ := h
  let A' := fun c v θ X (f t : index_pair_type_circuit_complexity_encoding (x + 1) w → F) => A c v (Sum.elim θ (Sum.elim X fun q => cond q.1 t f q.2))
  have s0 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, lo c a = q) → f q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h false q (by simpa using mt lo_surjective_below_conditional_gate_encoding_2 hq)
  have s1 : ∀ c v θ X f t, A' c v θ X f t ≠ 0 → ∀ q, (¬ ∃ a, hi_embedding c a = q) → t q = 0 := fun c v θ X f t h q hq =>
    supp c v _ h true q (by simpa using mt hi_surjective_above hq)
  refine ⟨fun c v θ X f t => A' c v θ X (Function.extend (lo c) f 0) (Function.extend (hi_embedding c) t 0),
    fun b X => G b fun q => X q.1 q.2, fun c v _ _ _ _ h1 h2 h3 h4 => sigma_decomposition_and_lattice.comp ⟨hA c v, norm_sup c v⟩ ?_,
    fun b _ h => (hG b).comp fun q => h q.1 q.2, fun b X => norm_squared_bound b _, fun X => ?_⟩
  · rintro (k | k | ⟨_ | _, k⟩)
    exacts [h1 k, h2 k, extend_preserves_finite_rank _ h3 k, extend_preserves_finite_rank _ h4 k]
  have := triangular_map fun q => X q.1 q.2
  simp only [← funext_iff] at this
  convert this using 2 with st
  rcases st with _ | b
  swap; · rfl
  refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => ?_
  have e : ∀ u : Fin 4 → index_pair_type_circuit_complexity_encoding (x + 1) w → F, ∏ v, A c v (Sum.elim θ (Sum.elim (X v) fun q => u (branch_index_selector v q.1) q.2)) =
      A' c 0 θ (X 0) (u 0) (u 2) * A' c 1 θ (X 1) (u 0) (u 3) * A' c 2 θ (X 2) (u 1) (u 3) *
        A' c 3 θ (X 3) (u 1) (u 2) := fun u => by
    have k : ∀ v, (fun q : Bool × index_pair_type_circuit_complexity_encoding (x + 1) w => u (branch_index_selector v q.1) q.2) =
        fun q => cond q.1 (u (branch_index_selector v true)) (u (branch_index_selector v false)) q.2 := fun v => funext fun ⟨b, k⟩ => by cases b <;> rfl
    simp only [k, Fin.prod_univ_four]
    rfl
  simp only [e]
  rw [sum_fin4_expand fun a b c' d => A' c 0 θ (X 0) a c' * A' c 1 θ (X 1) a d * A' c 2 θ (X 2) b d * A' c 3 θ (X 3) b c',
    sum_extend_embedding_four_arg (lo c) (hi_embedding c) _ fun a b c' d h => ?_]
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨fun q hq => ⟨s0 _ _ _ _ _ _ h.1.1.1 q hq, s0 _ _ _ _ _ _ h.2 q hq⟩,
    fun q hq => ⟨s1 _ _ _ _ _ _ h.2 q hq, s1 _ _ _ _ _ _ h.1.2 q hq⟩⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
