module

public import Proofs.sum_type_complexity_framework

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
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

lemma nonempty_construction_exists (π : Equiv.Perm J) : Nonempty (permutation_coding_structure π) := by
  obtain ⟨a, σ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := permutation_triple_decomposition π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (a_le_t_minus_invR_times_J_with_Q s y).1, fun s y => (a_le_t_minus_invR_times_J_with_Q s y).2.1, fun s y => (a_le_t_minus_invR_times_J_with_Q s y).2.2.1,
    fun s y => (a_le_t_minus_invR_times_J_with_Q s y).2.2.2, ackermann_bound_by_A⟩

namespace permutation_coding_structure
variable {π : Equiv.Perm J} (C : permutation_coding_structure π) {k : ℕ}

def first_coord_increases (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := inv_fun_decode k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma sigma_fix_iff_first_coord_eq (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma increases_implies_not_fixed {s y} (h : C.first_coord_increases s y) : C.σ s y ≠ y := fun e => by simp [first_coord_increases, e] at h
lemma increases_toggles_under_sigma {s y} (h : C.σ s y ≠ y) : C.first_coord_increases s (C.σ s y) ↔ ¬ C.first_coord_increases s y := by
  simp only [first_coord_increases, C.inv, Ne, C.sigma_fix_iff_first_coord_eq] at h ⊢; omega
lemma indicator_sum_eq_not_fixed (s y) : (is_unit_of_is_unit_submodule (C.first_coord_increases s y) + is_unit_of_is_unit_submodule (C.first_coord_increases s (C.σ s y)) : F) = is_unit_of_is_unit_submodule (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.first_coord_increases s y := fun t => C.increases_implies_not_fixed t h
    simp [h, this]
  · by_cases t : C.first_coord_increases s y <;> simp [C.increases_toggles_under_sigma h, h, t]
lemma u_extract_coord (hk : card J ≤ 2 ^ k) (y b i) : slice_u (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  encode_decode_roundtrip_combinatorics ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma eval_on_u (hk : card J ≤ 2 ^ k) (e s y b) :
    tuple_x e (C.u k y) (some (s, b)) = is_unit_of_is_unit_submodule (C.first_coord_increases s (cond b y (C.σ s y))) := by
  cases b <;> simp [tuple_x, C.u_extract_coord hk, first_coord_increases, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma distinguishes_y_or_sigma_y (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    extend_by_branch e₁ (C.u k y) s (is_unit_of_is_unit_submodule (C.first_coord_increases s y)) = extend_by_branch e₁ (C.u k z) s (is_unit_of_is_unit_submodule (C.first_coord_increases s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, inv_fun_decode k (C.a i j) t = inv_fun_decode k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← encode_injective_combinatorics.eq_iff, encode_decode_roundtrip_combinatorics ((C.lt ..).trans_le hk), encode_decode_roundtrip_combinatorics ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.sigma_fix_iff_first_coord_eq s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.first_coord_increases s y <;> by_cases b : C.first_coord_increases s z <;>
    simp only [funext_iff, extend_by_branch, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, a, b, ite_true, ite_false, extend_injective_iff_circuit_complexity_encoding_2, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold first_coord_increases at a b <;> grind

end permutation_coding_structure

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure auxiliary_structure_hensel_lift_main_2 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma auxiliary_structure_hensel_lift_main_2.base_tag_true {c : J → Option (Bool × Fin τ) → F} (h : auxiliary_structure_hensel_lift_main_2 c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def curry_at_pair (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × indexed_product_type R w → F) (p : (J × subexponential_growth R) × nested_bool_fin_sum_type R τ w) : F :=
  build_triple e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (tuple_x (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma u_uniqueness (h : auxiliary_structure_hensel_lift_main_2 c π) (C : permutation_coding_structure π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × indexed_product_type R w → F}
    (h1 : ∀ j, triple_complementary_flag (Fintype.equivFin J j) (slice_u (u j) true) (slice_u (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : pair_type_of_A_F (curry_at_pair e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [indicator_eq_sum] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, -⟩ := prop_to_field_indicator_nonzero_implies_true h3 (z, .inl false) t
      rw [funext_iff] at product_le_exponential complex_expression_le_bound
      rcases s with (_ | _) | s
      · exact absurd rfl card_le_two_pow_threshold
      · rw [← (h.tag z j t exponential_size_bound).1 fun i => product_le_exponential (.inr i)]
        exact ((extend_injective_iff_circuit_complexity_encoding_2 e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 complex_expression_le_bound p).symm
      · simpa [curry_at_pair, build_triple] using product_le_exponential (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.approximation_step_frobenius_approximation_convergence fun z => slice_u (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [slice_u, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (encode_injective_circuit_complexity_encoding_2 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (encode_injective_circuit_complexity_encoding_2 (this _ i)) j)

lemma identity_for_encoding (h : auxiliary_structure_hensel_lift_main_2 c π) (C : permutation_coding_structure π) :
    pair_collision_property (fun p : J × Bool => c p.1 none = 1) (fun p => is_unit_of_is_unit_submodule p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (is_unit_of_is_unit_submodule (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (pair_collision_equiv_sigma_invariance (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [permutation_coding_structure.u])
  rintro ⟨y, b⟩ t
  have t' := (h.base_tag_true (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.base_tag_true y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.base_tag_true y).2 t)
  have := h.tag z _ t₁ ((h.base_tag_true y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma sigma_pair_characterization (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (twisted_sum_map : J → V) :
    pair_collision_property (fun y => is_unit_of_is_unit_submodule (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => is_unit_of_is_unit_submodule (C.first_coord_increases s y))
      (fun y => Sum.elim (fun i => (is_unit_of_is_unit_submodule (some (s, o) = i) : F)) (extend_by_branch e₁ (C.u k y) s (is_unit_of_is_unit_submodule (C.first_coord_increases s y)))) twisted_sum_map ↔
    ∀ y, is_unit_of_is_unit_submodule (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → twisted_sum_map y = twisted_sum_map (C.σ s y) := by
  refine pair_collision_equiv_sigma_invariance (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.distinguishes_y_or_sigma_y e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.first_coord_increases s y <;> simp [C.increases_toggles_under_sigma n', a]

lemma eval_eq_shifted_under_sparsity (hk : card J ≤ 2 ^ k) (h : auxiliary_structure_hensel_lift_main_2 c π) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    pair_type_of_A_F (curry_at_pair e₁ e₂ e₃ c (C.u k) m) = is_unit_of_is_unit_submodule (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [indicator_eq_sum]
  refine prop_to_field_indicator_iff ?_
  rw [indexed_family_decomposition_iff (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 (this.symm.trans (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.2 rfl))).symm), Option.forall]
  refine (and_iff_right (identity_for_encoding e₂ h C)).trans ?_
  simp only [Function.comp_def, curry_at_pair, build_triple, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.eval_on_u hk, C.indicator_sum_eq_not_fixed, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (sigma_pair_characterization e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (extend_injective_iff_circuit_complexity_encoding_2 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((sigma_pair_characterization e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((sigma_pair_characterization e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma eval_inl_true_case (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (y s o) :
    curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      is_unit_of_is_unit_submodule (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [curry_at_pair, build_triple, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.eval_on_u hk, C.indicator_sum_eq_not_fixed]
lemma eval_inl_false_equals_hermitian_ratio (hk : card J ≤ 2 ^ k) (C : permutation_coding_structure π) (m : J → Bool × indexed_product_type R w → F) (y s o) :
    curry_at_pair e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = is_unit_of_is_unit_submodule (C.first_coord_increases s y) := by
  simp only [curry_at_pair, build_triple, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.eval_on_u hk]
lemma eval_bool_inl_true_gives_c (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × indexed_product_type R w → F) (y b) :
    curry_at_pair e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
