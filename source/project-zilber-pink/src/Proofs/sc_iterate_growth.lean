import Proofs.approximation_relation_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
attribute [local irreducible] nat_poly_bound_growth_bound_predicates

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, growth_param_conditions x → nat_poly_bound_growth_bound_predicates^[99] x ≤ F x
  tower_one_lower_bound : growth_param_conditions R
def sc_from_ack (m : ℕ) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (iterated_ack5_le_ack6 (iterate_R_ge_two b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def sc_from_ack_two {R : ℕ} (b : growth_param_conditions R) : Sc := sc_from_ack 2 b
def sc_from_growth {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨F, R, g.mono, fun x b => ((iterated_map_bound_bounded_k b).trans (bound_A_monotone 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def tower_10_pow_100 (j : ℕ) : ℕ := s.F^[j] s.R
theorem bounded_succ_instance (j : ℕ) : s.tower_10_pow_100 (j + 1) = s.F (s.tower_10_pow_100 j) := Function.iterate_succ_apply' _ _ _
theorem f_preserves_bound (j : ℕ) : growth_param_conditions (s.tower_10_pow_100 j) := j.rec s.tower_one_lower_bound fun j b => b.trans (((R_le_iterated_F _ _).trans (s.le _ b)).trans (s.bounded_succ_instance j).ge)
theorem approx_star (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : nat_poly_bound_growth_bound_predicates^[k] (s.tower_10_pow_100 j) ≤ s.tower_10_pow_100 (j + 1) :=
  (subring_monotonicity h _).trans ((s.le _ (s.f_preserves_bound j)).trans (s.bounded_succ_instance j).ge)
theorem up (h : i ≤ j := by omega) : s.tower_10_pow_100 i ≤ s.tower_10_pow_100 j := monotone_nat_of_le_succ (s.approx_star · 0) h
end Sc
theorem infl_bound_via_A {F : ℕ → ℕ} (g : fast_growing_structure F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class sc_reaches_class (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.tower_10_pow_100 j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem count_in_set (s : Sc) (n k : ℕ) {j : ℕ} [h : sc_reaches_class s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.tower_10_pow_100 k := h.le.trans (s.up l)
namespace sc_reaches_class
class bool_eq_true (b : Bool) : Prop where h : b = true
instance : bool_eq_true (no_index true) := ⟨rfl⟩
instance (priority := 10) self_2 [h : bool_eq_true (Nat.ble n 65536)] : sc_reaches_class s (no_index (OfNat.ofNat n)) 0 := ⟨iterate_R_ge_two s.tower_one_lower_bound (Nat.le_of_ble_eq_true h.h)⟩
instance tower_10_pow_100 : sc_reaches_class s (s.tower_10_pow_100 j) j := ⟨le_rfl⟩
instance height_of_base {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack_two b) R 0 := ⟨le_rfl⟩
instance height_of_apply {F R} {g : fast_growing_structure F} {b : growth_param_conditions R} : sc_reaches_class (sc_from_growth g b) R 0 := ⟨le_rfl⟩
instance height_of_iterated {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack k b) R 0 := ⟨le_rfl⟩
section
variable [a : sc_reaches_class s m i] [b : sc_reaches_class s n j]
instance mul : sc_reaches_class s (m * n) (max i j + 1) := ⟨(matrix_mul_span_mem (count_in_set s m _) (count_in_set s n _)).trans (s.approx_star _ 1)⟩
instance add : sc_reaches_class s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [count_in_set s m (max i j), count_in_set s n (max i j)]) ((sq_le_pow_three _).trans (s.approx_star _ 1))⟩
instance pow : sc_reaches_class s (m ^ n) (max i j + 1) := ⟨(two_pow_q_leq_C ((count_in_set s m _).trans (Nat.le_add_right _ _)) ((count_in_set s n _).trans (Nat.le_add_right _ _))).trans
  (s.approx_star _ 1)⟩
instance max_bound_bounded_arithmetic_instances_3_2 : sc_reaches_class s (max m n) (max i j) := ⟨max_le (count_in_set s m _) (count_in_set s n _)⟩
omit b
instance bounded_factorial_instance : sc_reaches_class s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (factorial_le_tower_exp _)).trans (s.approx_star _ 1)⟩
instance sub_2 : sc_reaches_class s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance bounded_div_instance : sc_reaches_class s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance height_range_card : sc_reaches_class s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : sc_reaches_class s x.1 i := ⟨x.2.le.trans a.le⟩
theorem congr_pred {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : sc_reaches_class s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : sc_reaches_class s (Fintype.card (Fin m)) i := congr_pred (Fintype.card_fin m)
end
instance lift_mul_invariance {_ : Fintype Unit} : sc_reaches_class s (Fintype.card Unit) 0 := congr_pred (a := ⟨iterate_R_ge_two s.tower_one_lower_bound⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : sc_reaches_class s (Fintype.card Empty) 0 := congr_pred (a := ⟨iterate_R_ge_two s.tower_one_lower_bound⟩) Fintype.card_empty
instance bool_card_bound {_ : Fintype Bool} : sc_reaches_class s (Fintype.card Bool) 0 := congr_pred (a := ⟨iterate_R_ge_two s.tower_one_lower_bound⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : sc_reaches_class s (Fintype.card σ) i] [sc_reaches_class s (Fintype.card τ) j]
instance prod_card_bound {_ : Fintype (σ × τ)} : sc_reaches_class s (Fintype.card (σ × τ)) (max i j + 1) := congr_pred (Fintype.card_prod σ τ)
instance submatrix_2 {_ : Fintype (σ ⊕ τ)} : sc_reaches_class s (Fintype.card (σ ⊕ τ)) (max i j + 1) := congr_pred (Fintype.card_sum (α := σ) (β := τ))
instance of_Over_pair {_ : Fintype (τ → σ)} : sc_reaches_class s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact congr_pred Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : sc_reaches_class s (Fintype.card (Option σ)) (max i 0 + 1) := congr_pred (a := add (b := ⟨iterate_R_ge_two s.tower_one_lower_bound⟩)) Fintype.card_option
instance subtype_card_bound {p : σ → Prop} {_ : Fintype {x // p x}} : sc_reaches_class s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) F_S_inverse (t : Finset σ) : sc_reaches_class s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance rank_K_K_reaches_class_zero : sc_reaches_class s (to_lex_ordering K K) 0 := ⟨iterate_R_ge_two s.tower_one_lower_bound (k := 1)⟩
instance dimension_product_bound : sc_reaches_class s (to_lex_ordering ℝ ℂ) 0 := ⟨iterate_R_ge_two s.tower_one_lower_bound (k := 2)⟩
instance rank_K_unit_reaches_class_zero : sc_reaches_class s (to_lex_ordering K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [derivation_basis_structure K α] [derivation_basis_structure K β] [sc_reaches_class s (to_lex_ordering K α) i] [sc_reaches_class s (to_lex_ordering K β) j] {_ : Fintype σ} {_ : Fintype τ} [sc_reaches_class s (Fintype.card σ) k]
  [sc_reaches_class s (Fintype.card τ) l]
instance rank_K_prod_reaches_class_max_plus_one : sc_reaches_class s (to_lex_ordering K (α × β)) (max i j + 1) := congr_pred (m := to_lex_ordering K α + to_lex_ordering K β) Fintype.card_sum
instance function_finite_dimensional_bound : sc_reaches_class s (to_lex_ordering K (σ → α)) (max k i + 1) := congr_pred (m := Fintype.card σ * to_lex_ordering K α) (Fintype.card_prod _ _)
instance rank_increasing_threshold : sc_reaches_class s (to_lex_ordering K (Matrix σ τ α)) (max k (max l i + 1) + 1) := function_finite_dimensional_bound (α := τ → α)
end sc_reaches_class

variable [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] [derivation_basis_structure K γ] [derivation_basis_structure K E]
class algebraic_element (K : Type) [Field K] (s : Sc) {β : Type} [derivation_basis_structure K β] (b : β) (j : outParam ℕ) : Prop where al : coordinate_integrality K (s.tower_10_pow_100 j) b
class transcendental_witness (K : Type) [Field K] (s : Sc) {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : to_lex_ordering K α ≤ s.tower_10_pow_100 j
  h : hermitian_complex_structure K (s.tower_10_pow_100 j) f
class strong_transcendental_witness (K : Type) [Field K] (s : Sc) {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] (f : α → β) (j : outParam ℕ) : Prop where p : transcendental_witness K s f j
variable (K β) in
class linear_constraints [AddCommGroup β] : Prop where add : ∀ x y : β, derivation_basis_structure.e (K := K) (x + y) = derivation_basis_structure.e x + derivation_basis_structure.e y
variable (K E) in
class PerfectoidData [CommRing E] : Prop extends linear_constraints K E where
  prod : ∀ {α ι : Type} [derivation_basis_structure K α] {R : ℕ}, growth_param_conditions R → to_lex_ordering K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, hermitian_complex_structure K R (f i)) →
    hermitian_complex_structure K (nat_poly_bound_growth_bound_predicates^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, growth_param_conditions R → vanishing_ideal_cone_geometry R z → coordinate_integrality K (nat_poly_bound_growth_bound_predicates^[8] R) z
  la : ∀ {R : ℕ} {z : E}, growth_param_conditions R → coordinate_integrality K R z → vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[8] R) z
instance : PerfectoidData K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (height_prod_le n c h) (subring_monotonicity (by omega) _)
  al _ h _ := denominator_monotone h (R_le_iterated_F _ _)
  la _ h := denominator_monotone (h ()) (R_le_iterated_F _ _)
instance : PerfectoidData ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := finite_product_algebraic b n
  al b := complex_algebraic_membership b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (bounded_add_tower_exp_and_integral_bounds (R := nat_poly_bound_growth_bound_predicates^[4] R) (denominator_monotone (algebraic_element_preserved_forward Complex.ofRealHom (h (0 : Fin 2))) (R_le_iterated_F 4 R))
    (set_closed_under_mul_representation_galois_scaled_hom (algebraic_element_preserved_forward Complex.ofRealHom (h (1 : Fin 2))) (root_of_power_implies_root b 1 (by omega) (by simp)) (iterate_R_ge_two b)) ((iterate_R_ge_two b).trans (R_le_iterated_F 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : linear_constraints K α] [v : linear_constraints K β] [Fintype σ] [Fintype τ]
instance : linear_constraints K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : linear_constraints K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : linear_constraints K (Matrix σ τ α) := inferInstanceAs (linear_constraints K (σ → τ → α))
instance algebraic_element.integrable_zero_2 : algebraic_element K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two s.tower_one_lower_bound)⟩
end
namespace algebraic_element
theorem up {b : β} (h : algebraic_element K s b i) (l : i ≤ j := by omega) : coordinate_integrality K (s.tower_10_pow_100 j) b := fun x => denominator_monotone (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : algebraic_element K s a i] [h' : algebraic_element K s b j] : algebraic_element K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) primrec_fst_of_tuple [Fintype σ] {b : σ → β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance action_preserves_membership [Field E] [r : PerfectoidData K E] {z : E} [h : algebraic_element K s z i] : algebraic_element K s z⁻¹ (i + 1) :=
  ⟨fun y => denominator_monotone (r.al ((s.f_preserves_bound i).trans (R_le_iterated_F 8 _)) (property_preserved_under_inverse (r.la (s.f_preserves_bound i) h.al)) y) (s.approx_star i 16)⟩
variable [CommRing E] [r : PerfectoidData K E]
theorem of_exists_and_bound {z : E} (h : vanishing_ideal_cone_geometry (s.tower_10_pow_100 i) z) : algebraic_element K s z (i + 1) := ⟨fun y => denominator_monotone (r.al (s.f_preserves_bound i) h y) (s.approx_star i 8)⟩
instance int {c : ℤ} [h : sc_reaches_class s c.natAbs i] : algebraic_element K s (c : E) (i + 1) := of_exists_and_bound (alpha_k_is_integer ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (iterate_R_ge_two (s.f_preserves_bound i)))
instance lift_compat_map_eq [h : sc_reaches_class s n i] : algebraic_element K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance one_2 : algebraic_element K s (1 : E) 1 := Nat.cast_one (R := E) ▸ lift_compat_map_eq (h := ⟨iterate_R_ge_two s.tower_one_lower_bound⟩)
instance self_2 [n.AtLeastTwo] [sc_reaches_class.bool_eq_true (Nat.ble n 65536)] : algebraic_element K s (no_index (OfNat.ofNat n) : E) 1 := lift_compat_map_eq (h := .self_2)
instance proj_first_component [derivation_basis_structure K ℂ] [PerfectoidData K ℂ] : algebraic_element K s Complex.I 1 := of_exists_and_bound (root_of_power_implies_root (s.f_preserves_bound 0) 1 (by omega) (by simp))
end algebraic_element

end fast_growing_bounds_algebraic.K
