import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.rational_polynomial_bounds
open Set

theorem sum_encoding_exists {α : Type} {partition_data : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (monomial_to_poly : ∀ {b b' Y}, b ≤ b' → partition_data b Y → partition_data b' Y) (few_optimal_unfold : ∀ b Z, partition_data b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, partition_data (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → partition_data b Y → T Y ⊆ O Y ∨ ∃ Z, partition_data b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → partition_data b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, partition_data (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, l_fixes_vector_c⟩ := few_optimal_unfold b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => monomial_to_poly k (l_fixes_vector_c W (s m))⟩
    obtain ⟨f1, f2, l_fixes_vector_c⟩ := few_optimal_unfold b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (l_fixes_vector_c W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (compatible_subring_structure multiplicative_submultiplicative : Set A → Prop)
def vector_weight_support (W : Set A) : Prop := compatible_subring_structure W ∧ W.Nonempty ∧ ∀ Y Z, compatible_subring_structure Y → compatible_subring_structure Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def seminorm_vanishes_on_j (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, vector_weight_support compatible_subring_structure (c i) ∧ c i ⊆ W}
def col_dot_symm (W : Set A) : ℤ := (sInf {n | ∃ S, multiplicative_submultiplicative S ∧ W ⊆ S ∧ seminorm_vanishes_on_j compatible_subring_structure S = n} : ℕ) - (seminorm_vanishes_on_j compatible_subring_structure W : ℤ)
def growth_bound_structure (V W : Set A) : Prop := vector_weight_support compatible_subring_structure W ∧ W ⊆ V ∧ ∀ W', vector_weight_support compatible_subring_structure W' → W ⊂ W' → W' ⊆ V → col_dot_symm compatible_subring_structure multiplicative_submultiplicative W < col_dot_symm compatible_subring_structure multiplicative_submultiplicative W'
end
def polynomial_nat_bounded_by_power {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem lift_map_ring_equiv_compat {A B : Type} {X : Set A} {τ : A → B} {compatible_subring_structure multiplicative_submultiplicative : Set A → Prop} {ring_like_rel h_integral_nullstellensatz : Set B → Prop} {S : Set B}
    (bounded_of_succ : ∀ Z, ring_like_rel Z → compatible_subring_structure (polynomial_nat_bounded_by_power X τ Z)) (up : ∀ Y, compatible_subring_structure Y → ∃ Z, ring_like_rel Z ∧ Z ⊆ S ∧ polynomial_nat_bounded_by_power X τ Z = Y)
    (h : ∀ Z Z', ring_like_rel Z → ring_like_rel Z' → Z ⊆ S → polynomial_nat_bounded_by_power X τ Z ⊆ polynomial_nat_bounded_by_power X τ Z' → Z ⊆ Z') (e0 : ring_like_rel ∅) (un : ∀ Y Z, ring_like_rel Y → ring_like_rel Z → ring_like_rel (Y ∪ Z))
    (sp : ∀ Y, multiplicative_submultiplicative Y ↔ ∃ T, h_integral_nullstellensatz T ∧ T ⊆ S ∧ Y = polynomial_nat_bounded_by_power X τ T) (hS : h_integral_nullstellensatz S) (c0 : ∀ T, h_integral_nullstellensatz T → ring_like_rel T)
    (s0 : ∀ W, vector_weight_support ring_like_rel W → ∃ T, IsLeast {T | h_integral_nullstellensatz T ∧ W ⊆ T} T) (iterate_four_eq_compose : ∀ W W', W ⊆ W' → seminorm_vanishes_on_j ring_like_rel W ≤ seminorm_vanishes_on_j ring_like_rel W')
    {V : Set B} (v1 : ring_like_rel V) (v2 : V ⊆ S) : {Y | growth_bound_structure compatible_subring_structure multiplicative_submultiplicative (polynomial_nat_bounded_by_power X τ V) Y} ⊆ polynomial_nat_bounded_by_power X τ '' {W | growth_bound_structure ring_like_rel h_integral_nullstellensatz V W} := by
  have monomial_to_poly : ∀ {Z Z'}, Z ⊆ Z' → polynomial_nat_bounded_by_power X τ Z ⊆ polynomial_nat_bounded_by_power X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, ring_like_rel Z → ring_like_rel Z' → Z ⊆ S → Z' ⊆ S → (polynomial_nat_bounded_by_power X τ Z ⊂ polynomial_nat_bounded_by_power X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, monomial_to_poly⟩ (not_congr ⟨h _ _ b a d, monomial_to_poly⟩)
  have s1 : ∀ W, vector_weight_support ring_like_rel W → W ⊆ S → vector_weight_support compatible_subring_structure (polynomial_nat_bounded_by_power X τ W) := fun W w c =>
    ⟨bounded_of_succ W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, one_le_y_x, -, rfl⟩ := up Y y
      obtain ⟨Z, integer_matrix_one, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z one_le_y_x integer_matrix_one (h W _ w.1 (un _ _ one_le_y_x integer_matrix_one) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp monomial_to_poly monomial_to_poly⟩
  have s2 : ∀ Y, vector_weight_support compatible_subring_structure Y → ∃ W, vector_weight_support ring_like_rel W ∧ W ⊆ S ∧ polynomial_nat_bounded_by_power X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (bounded_of_succ Y a) (bounded_of_succ Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have good_dim : ∀ Z, ring_like_rel Z → Z ⊆ S → seminorm_vanishes_on_j compatible_subring_structure (polynomial_nat_bounded_by_power X τ Z) = seminorm_vanishes_on_j ring_like_rel Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, matrix_right_inverse, matrix_left_inverse⟩ => by
      choose W w_of_EE_identity w_of_WEx_identity W_cubed_zero using fun i => s2 _ (matrix_left_inverse i).1
      exact ⟨W, fun i i' u => (lt (w_of_EE_identity i).1 (w_of_EE_identity i').1 (w_of_WEx_identity i) (w_of_WEx_identity i')).1 (by rw [W_cubed_zero, W_cubed_zero]; exact matrix_right_inverse u),
        fun i => ⟨w_of_EE_identity i, h _ _ (w_of_EE_identity i).1 z (w_of_WEx_identity i) (by rw [W_cubed_zero]; exact (matrix_left_inverse i).2)⟩⟩,
    fun ⟨k, matrix_right_inverse, matrix_left_inverse⟩ => ⟨fun i => polynomial_nat_bounded_by_power X τ (k i), fun i i' u => (lt (matrix_left_inverse i).1.1 (matrix_left_inverse i').1.1 ((matrix_left_inverse i).2.trans c)
      ((matrix_left_inverse i').2.trans c)).2 (matrix_right_inverse u), fun i => ⟨s1 _ (matrix_left_inverse i).1 ((matrix_left_inverse i).2.trans c), monomial_to_poly (matrix_left_inverse i).2⟩⟩⟩)
  have relation_monotone_zero_level : ∀ W, vector_weight_support ring_like_rel W → W ⊆ S → col_dot_symm compatible_subring_structure multiplicative_submultiplicative (polynomial_nat_bounded_by_power X τ W) = col_dot_symm ring_like_rel h_integral_nullstellensatz W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, sum_bounded_by_next_growth⟩ := s0 W w
    have tsum_power_series : T ⊆ S := sum_bounded_by_next_growth ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, multiplicative_submultiplicative Y ∧ polynomial_nat_bounded_by_power X τ W ⊆ Y ∧ seminorm_vanishes_on_j compatible_subring_structure Y = n} (seminorm_vanishes_on_j ring_like_rel T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, tsum_power_series, rfl⟩, monomial_to_poly t2, good_dim T (c0 T t1) tsum_power_series⟩, by
        rintro _ ⟨Y, y, triple_product_of_t_minus_one_is_zero, rfl⟩
        obtain ⟨T', u1, double_submodule_via_product, rfl⟩ := (sp Y).1 y
        rw [good_dim T' (c0 T' u1) double_submodule_via_product]
        exact iterate_four_eq_compose _ _ (sum_bounded_by_next_growth ⟨u1, h _ _ w.1 (c0 T' u1) c triple_product_of_t_minus_one_is_zero⟩)⟩
    have b : IsLeast {n | ∃ T, h_integral_nullstellensatz T ∧ W ⊆ T ∧ seminorm_vanishes_on_j ring_like_rel T = n} (seminorm_vanishes_on_j ring_like_rel T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, double_submodule_via_product, rfl⟩; exact iterate_four_eq_compose _ _ (sum_bounded_by_next_growth ⟨u1, double_submodule_via_product⟩)⟩
    rw [col_dot_symm, col_dot_symm, a.csInf_eq, b.csInf_eq, good_dim W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← relation_monotone_zero_level W w c, ← relation_monotone_zero_level W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (monomial_to_poly u')

end fast_growing_bounds_algebraic.B.rational_polynomial_bounds
