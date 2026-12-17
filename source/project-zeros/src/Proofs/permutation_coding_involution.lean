module

public import Proofs.sum_type_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure permutation_coding_structure (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  approximation_step_frobenius_approximation_convergence : ∀ b : J → Fin 3 → ℕ, (∀ y, triple_complementary_flag (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma perm_witness_nonempty (π : Equiv.Perm J) : Nonempty (permutation_coding_structure π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := zmod_polynomial_update π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace permutation_coding_structure
variable {π : Equiv.Perm J} (C : permutation_coding_structure π) {k : ℕ}

def first_coord_increases (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := inv_fun_decode k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma sigma_fixed_iff_first_component_eq (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma implies_sigma_moves {s y} (h : C.first_coord_increases s y) : C.σ s y ≠ y :=
  fun e => by simp [first_coord_increases, e] at h
lemma complement_when_moved {s y} (h : C.σ s y ≠ y) : C.first_coord_increases s (C.σ s y) ↔ ¬ C.first_coord_increases s y := by
  have := (C.sigma_fixed_iff_first_component_eq s y).not.1 h
  simp only [first_coord_increases, C.inv]; omega
lemma indicator_sum_x (s y) : (of_submodule (C.first_coord_increases s y) + of_submodule (C.first_coord_increases s (C.σ s y)) : F) = of_submodule (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, negative_eq_zero fun r => C.implies_sigma_moves r h]
  · rw [positive_eq_one (p := C.σ s y ≠ y) h, prop_to_field_indicator_iff (C.complement_when_moved h)]
    by_cases r : C.first_coord_increases s y <;> simp [r]
lemma u_k_component_formula (hk : card J ≤ 2 ^ k) (y b i) : slice_u (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [slice_u, permutation_coding_structure.u]; exact binary_inverse_left ((C.lt _ _).trans_le hk)
lemma eval_on_u (hk : card J ≤ 2 ^ k) (e s y b) :
    tuple_x e (C.u k y) (some (s, b)) = of_submodule (C.first_coord_increases s (cond b y (C.σ s y))) := by
  cases b <;> simp [tuple_x, C.u_k_component_formula hk, first_coord_increases, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma injective_on_a_components (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    inv_fun_decode k (C.a y i) = inv_fun_decode k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← binary_inverse_left ((C.lt y i).trans_le hk), e, binary_inverse_left ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma extend_formula (s y) : extend_by_branch e₁ (C.u k y) s (of_submodule (C.first_coord_increases s y)) =
    Function.extend e₁ (fun q => inv_fun_decode k (C.a (cond q.1 (if C.first_coord_increases s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.first_coord_increases s y <;>
    simp only [extend_by_branch, r, prop_to_field_indicator_true, prop_to_field_indicator_false, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [permutation_coding_structure.u, C.pos]
lemma unique_preimage (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    extend_by_branch e₁ (C.u k y) s (of_submodule (C.first_coord_increases s y)) = extend_by_branch e₁ (C.u k z) s (of_submodule (C.first_coord_increases s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.sigma_fixed_iff_first_component_eq s y).not.1 n
  have := C.complement_when_moved n
  rw [C.extend_formula e₁, C.extend_formula e₁]
  refine (funext_iff.trans (extend_injective_iff_circuit_complexity_encoding_3 e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.injective_on_a_components hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.first_coord_increases s y <;> by_cases r2 : C.first_coord_increases s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end permutation_coding_structure

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure permutation_encoding_structure (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma permutation_encoding_structure.base_tag_true {c : J → Option (Bool × Fin τ) → F} (h : permutation_encoding_structure c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def curry_at_pair (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × indexed_product_type R w → F) (p : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ
    w) : F :=
  build_triple e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (tuple_x (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma u_equals_config_u_under_symmetry (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    indexed_product_type R w → F}
    (h1 : ∀ j, triple_complementary_flag (Fintype.equivFin J j) (slice_u (u j) true) (slice_u (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : well_typed_assignment (curry_at_pair e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [prob_eq_filter_card_div_total] at h3; replace h3 := entropy_decomposition_determinant.circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true h3
  have valuation_extension_property_via_adjoin : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((extend_injective_iff_circuit_complexity_encoding_3 e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [curry_at_pair, build_triple] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.approximation_step_frobenius_approximation_convergence fun z => slice_u (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show slice_u (u (π y)) true = slice_u (u y) false from
      funext fun i => congrArg fin_function_fin_equiv_combinatorics (funext fun j => valuation_extension_property_via_adjoin y (i, j))] at this
  have hl : ∀ z b i, slice_u (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [slice_u, valuation_extension_property_via_adjoin, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (encode_injective_circuit_complexity_encoding_4 (hl z b i)) j

lemma property_of_extend (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) :
    pair_collision_property (fun p : J × Bool => c p.1 none = 1) (fun p => of_submodule p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (of_submodule (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.base_tag_true _).1 (by rwa [hi])
  refine (pairwise_invariant_characterization (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [permutation_coding_structure.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.base_tag_true y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.base_tag_true y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma iff_invariance_under_sigma (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (embed_fin_d_to_V : J → V) :
    pair_collision_property (fun y => of_submodule (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => of_submodule (C.first_coord_increases
                            s y))
      (fun y => Sum.elim (fun i => (of_submodule (some (s, o) = i) : F)) (extend_by_branch e₁ (C.u k y) s (of_submodule (C.first_coord_increases s
          y)))) embed_fin_d_to_V ↔
    ∀ y, of_submodule (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → embed_fin_d_to_V y = embed_fin_d_to_V (C.σ s y) := by
  have n : ∀ y, of_submodule (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => entropy_decomposition_determinant.circuit_complexity_encoding.prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul_eq_one a)
  refine pairwise_invariant_characterization (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show of_submodule (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.first_coord_increases s y <;> simp [r, C.complement_when_moved (n y a)]
  · rw [← C.unique_preimage e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma eval_equals_indicator (hk : card J ≤ 2 ^ k) (h : permutation_encoding_structure c π) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    well_typed_assignment (curry_at_pair e₁ e₂ e₃ c (C.u k) m) = of_submodule (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (of_submodule (some (s, o) = i) : F)) (extend_by_branch e₁ (C.u k y) s (of_submodule (C.first_coord_increases s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [curry_at_pair, build_triple, C.eval_on_u hk]
  have property_B_monotone_in_R : ∀ y s o, curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      of_submodule (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [curry_at_pair, build_triple, C.eval_on_u hk, C.indicator_sum_x]
  have sr : ∀ y s o, curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      of_submodule (C.first_coord_increases s y) := by
    intro y s o; simp [curry_at_pair, build_triple, C.eval_on_u hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × subexponential_growth R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [prob_eq_filter_card_div_total]; refine prop_to_field_indicator_iff ((blockwise_multilinear_decomposition E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, curry_at_pair, build_triple] at this ⊢
    first | exact (entropy_decomposition_determinant.circuit_complexity_encoding.indicator_prop_eq_one_iff.1 this.symm).symm | exact (entropy_decomposition_determinant.circuit_complexity_encoding.indicator_prop_eq_one_iff.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, property_B_monotone_in_R, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (extend_injective_iff_circuit_complexity_encoding_3 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((iff_invariance_under_sigma e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, property_B_monotone_in_R, sr, st] at H1
      exact congrFun ((iff_invariance_under_sigma e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact property_of_extend e₂ h C
    simp only [Function.comp_def, E, property_B_monotone_in_R, sr, st]
    refine (iff_invariance_under_sigma e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma inl_true_eval (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (y s o) :
    curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      of_submodule (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [curry_at_pair, build_triple, C.eval_on_u hk, C.indicator_sum_x]
lemma inl_false_eval_masking_complexity_framework (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (y s o) :
    curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = of_submodule (C.first_coord_increases s y) := by
  simp [curry_at_pair, build_triple, C.eval_on_u hk]
lemma eval_bool_inl_true_gives_c (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × indexed_product_type R w → F) (y b) :
    curry_at_pair e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
