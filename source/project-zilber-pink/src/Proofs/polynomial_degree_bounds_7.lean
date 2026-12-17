import Proofs.sc_iterate_growth

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] [derivation_basis_structure K γ] [derivation_basis_structure K δ] [derivation_basis_structure K E]

theorem filter_add_step (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : strong_transcendental_witness K s f j] (l : j ≤ n := by first | decide | omega) : hermitian_complex_structure K (s.tower_10_pow_100 n) f :=
  mono h.p.h (s.up l)
theorem cons_bit (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : strong_transcendental_witness K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    coordinate_integrality K (s.tower_10_pow_100 n) b := fun x =>
  let ⟨P, p, e⟩ := filter_add_step s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance strong_transcendental_witness.of_exists_and_bound {f : α → β} [h : transcendental_witness K s f i] : strong_transcendental_witness K s f i := ⟨h⟩
namespace transcendental_witness
theorem up {f : α → β} (h : transcendental_witness K s f i) (l : i ≤ j := by omega) : transcendental_witness K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem of_exists_and_bound {f : α → β} [sc_reaches_class s (to_lex_ordering K α) i] {R : ℕ} (h : hermitian_complex_structure K R f) [sc_reaches_class s R j] : transcendental_witness K s f (max i j) := ⟨count_in_set s _ _, mono h (count_in_set s _ _)⟩
theorem iterate_99 {f : α → β} (c : to_lex_ordering K α ≤ s.tower_10_pow_100 i) (h : hermitian_complex_structure K (nat_poly_bound_growth_bound_predicates^[k] (s.tower_10_pow_100 i)) f) (l : k ≤ 99 := by omega) : transcendental_witness K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.approx_star i k l)⟩
theorem congr_pred {f g : α → β} (h : transcendental_witness K s f i) (e : ∀ a, g a = f a) : transcendental_witness K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : transcendental_witness K s g i) (α : Type) [derivation_basis_structure K α] (f : α → β) (j : ℕ) [h' : strong_transcendental_witness K s f j] :
    transcendental_witness K s (fun a => g (f a)) (max i j + 1) := iterate_99 h'.p.up.c (P.comp h'.p.up.c h.up.c (iterate_R_ge_two (s.f_preserves_bound _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) iInf_mem_x {f : α → σ → β} [sc_reaches_class s (to_lex_ordering K α) i] [h : ∀ x, transcendental_witness K s (fun a => f a x) j] : transcendental_witness K s f (max i j) :=
  ⟨count_in_set s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) primrec_fst_of_tuple {f : α → σ → β} {x : σ} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem matrix_eq_entrywise {f : α → Matrix σ τ β} (h : transcendental_witness K s f i) (x y) : transcendental_witness K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem of_entries {f : α → Matrix σ τ β} (c : to_lex_ordering K α ≤ s.tower_10_pow_100 i) (h : ∀ x y, transcendental_witness K s (fun a => f a x y) i) : transcendental_witness K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance transpose_2 {f : α → Matrix σ τ β} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a)ᵀ) i := of_entries h.c fun x y => h.matrix_eq_entrywise y x
instance matrix_submatrix_2 {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : transcendental_witness K s f i] :
    transcendental_witness K s (fun a => (f a).submatrix p q) i := of_entries h.c fun x y => h.matrix_eq_entrywise (p x) (q y)
local instance swap_sum_components {f : α → σ → β} {p : τ → σ} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] :
    transcendental_witness K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance base_case_zero_index {f : α → Matrix σ τ β} {g : β → γ} [h' : transcendental_witness K s g j] [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a).map g) (max j i + 1) :=
  of_entries h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance prod_fst_x {f : α → β × γ} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] : transcendental_witness K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance ite_bound {p : Prop} {_ : Decidable p} {f g : α → β} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] :
    transcendental_witness K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : sc_reaches_class s (to_lex_ordering K α) i] : transcendental_witness K s (fun a : α => a) i := ⟨h.le, approx_poly_identity (iterate_R_ge_two (s.f_preserves_bound i))⟩
instance id_function [h : sc_reaches_class s (to_lex_ordering K α) i] : transcendental_witness K s (id : α → α) i := id'
instance prod_fst_instance [h : sc_reaches_class s (to_lex_ordering K (α × β)) i] : transcendental_witness K s (Prod.fst : α × β → α) i := prod_fst_x (h := id')
instance prod_snd_instance [h : sc_reaches_class s (to_lex_ordering K (α × β)) i] : transcendental_witness K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : algebraic_element K s b j] [sc_reaches_class s (to_lex_ordering K α) i] : transcendental_witness K s (fun _ : α => b) (max i j) := ⟨count_in_set s _ _, ring_hom_agreement_on_vanishing_elements h.up⟩
theorem comp₂ {g : β → γ → δ} (h : transcendental_witness K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [derivation_basis_structure K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : strong_transcendental_witness K s f j] [v : strong_transcendental_witness K s f' k] : transcendental_witness K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : linear_constraints K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : to_lex_ordering K α ≤ s.tower_10_pow_100 i) (u : t.card ≤ s.tower_10_pow_100 i) (h : ∀ x ∈ t, transcendental_witness K s (f x) i) :
    transcendental_witness K s (fun a => ∑ x ∈ t, f x a) (i + 1) := iterate_99 c (ofFn_truncation fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show derivation_basis_structure.e _ = ∑ x ∈ t, derivation_basis_structure.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.height_sum_le_bounded_arithmetic_instances_3 u fun x m => co (h x m).h y)
local instance height_sum_le_bounded_arithmetic_instances_3 {t : Finset ι} {f : α → ι → β} [sc_reaches_class s (to_lex_ordering K α) i] [sc_reaches_class s t.card k] [h : ∀ x, transcendental_witness K s (fun a => f a x) j] :
    transcendental_witness K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (count_in_set s _ _) (count_in_set s _ _) fun x _ => (h x).up
variable [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j]
local instance add : transcendental_witness K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (iterate_R_ge_two (s.f_preserves_bound _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).congr_pred fun _ => by simp
omit h' in
local instance neg_2 : transcendental_witness K s (fun a => -f a) (i + 1) := iterate_99 (k := 8) h.c (ofFn_truncation fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.height_prod_le (t := univ) (f := fun b a => cond b (derivation_basis_structure.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (iterate_R_ge_two (s.f_preserves_bound i) (k := 2))
    fun | true, _ => co h.h y | false, _ => ring_hom_agreement_on_vanishing_elements fun _ => alpha_k_is_integer (by simpa using iterate_R_ge_two (s.f_preserves_bound i) (k := 1)) (iterate_R_ge_two (s.f_preserves_bound i))))
local instance sub_2 : transcendental_witness K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).congr_pred fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : PerfectoidData K E]
theorem prod_complexity {t : Finset ι} {f : ι → α → E} (c : to_lex_ordering K α ≤ s.tower_10_pow_100 i) (u : t.card ≤ s.tower_10_pow_100 i) (h : ∀ x ∈ t, transcendental_witness K s (f x) i) :
    transcendental_witness K s (fun a => ∏ x ∈ t, f x a) (i + 1) := iterate_99 c (r.prod (s.f_preserves_bound i) c u fun x m => (h x m).h)
instance height_prod_le {t : Finset ι} {f : α → ι → E} [sc_reaches_class s (to_lex_ordering K α) i] [sc_reaches_class s t.card k] [h : ∀ x, transcendental_witness K s (fun a => f a x) j] :
    transcendental_witness K s (fun a => t.prod (f a)) (max i (max k j) + 1) := prod_complexity (count_in_set s _ _) (count_in_set s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] : transcendental_witness K s (fun a => f a * g a) (max i j + 1) :=
  (prod_complexity (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (iterate_R_ge_two (s.f_preserves_bound _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).congr_pred
    fun _ => by simp
instance pow {f : α → E} [h : transcendental_witness K s f i] [sc_reaches_class s n j] : transcendental_witness K s (fun a => f a ^ n) (max i j + 1) :=
  (prod_complexity (t := range n) (f := fun _ => f) h.up.c (count_in_set s _ _) fun _ _ => h.up).congr_pred fun _ => by simp
instance bounded_div_instance {E : Type} [derivation_basis_structure K E] [Field E] [PerfectoidData K E] {f : α → E} {c : E} [algebraic_element K s c j] [h : transcendental_witness K s f i] :
    transcendental_witness K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.c⟩
  mul.congr_pred fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [sc_reaches_class s (Fintype.card τ) k]
local instance dot_product {f g : α → τ → E} [h : transcendental_witness K s f i] [transcendental_witness K s g j] : transcendental_witness K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (count_in_set s (Fintype.card τ) _) fun _ _ => mul.up
local instance map_submodule_by_linear {f : α → Matrix σ τ E} {g : α → τ → E} [h : transcendental_witness K s f i] [transcendental_witness K s g j] :
    transcendental_witness K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (dot_product (h := row (h := h))).h y.2⟩
local instance vec_mul_matrix_col_expansion {f : α → τ → E} {g : α → Matrix τ σ E} [h : transcendental_witness K s f i] [transcendental_witness K s g j] :
    transcendental_witness K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := map_submodule_by_linear.congr_pred fun _ => (mulVec_transpose _ _).symm
instance factorial_power_bound_inductive_growth_and_conjugacy_bounds {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] :
    transcendental_witness K s (fun a => f a * g a) (max k (max i j + 1) + 1) := of_entries h.up.c fun x y => dot_product (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance main_result_step_one {f : α → Matrix τ τ E} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (count_in_set s (Fintype.card τ) _) fun _ _ => (primrec_fst_of_tuple (h := row (h := h))).up
variable [DecidableEq τ]
instance matrix_mul_instance_degree_bound {f g : α → Matrix τ τ E} [transcendental_witness K s f i] [transcendental_witness K s g j] :
    transcendental_witness K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := factorial_power_bound_inductive_growth_and_conjugacy_bounds
instance e_is_idempotent {f : α → Matrix τ τ E} [transcendental_witness K s f i] : transcendental_witness K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := factorial_power_bound_inductive_growth_and_conjugacy_bounds.congr_pred fun _ => pow_two _
instance uniform_ball {f : α → Matrix τ τ E} [transcendental_witness K s f i] : transcendental_witness K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  factorial_power_bound_inductive_growth_and_conjugacy_bounds.congr_pred fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => (f a).det) (max k i + 3) :=
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (count_in_set s _ _)) fun p _ =>
    have : sc_reaches_class s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (iterate_R_ge_two s.tower_one_lower_bound)⟩
    mul.up).congr_pred fun _ => det_apply' _
omit [sc_reaches_class s (Fintype.card τ) k]
local instance digit_weighted_with_piecewise_gamma {f : α → τ → E} [h : transcendental_witness K s f i] : transcendental_witness K s (fun a => diagonal (f a)) i :=
  have : sc_reaches_class s (to_lex_ordering K α) i := ⟨h.c⟩
  of_entries h.c fun _ _ => ite_bound.up
instance _root_.fast_growing_bounds_algebraic.K.algebraic_element.one_matrix_degree_bound : algebraic_element K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change vanishing_ideal_cone_geometry _ (derivation_basis_structure.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [algebraic_element.one_2.al _, algebraic_element.integrable_zero_2.up (by omega) _]⟩
instance _root_.fast_growing_bounds_algebraic.K.algebraic_element.pi_single_one_degree_bound {x : τ} : algebraic_element K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ algebraic_element.row (h := algebraic_element.one_matrix_degree_bound)
end
end transcendental_witness
variable (K E β) in
class smul_degree_class [SMul E β] : Prop where
  h : ∀ {α : Type} [derivation_basis_structure K α] {s i} {f : α → E} {g : α → β}, transcendental_witness K s f i → transcendental_witness K s g i → transcendental_witness K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : smul_degree_class K β E] [v : smul_degree_class K γ E] [Fintype σ] [Fintype τ]
instance : smul_degree_class K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.primrec_fst_of_tuple (h := h'))).h y.2⟩⟩
instance : smul_degree_class K (Matrix σ τ β) E := inferInstanceAs (smul_degree_class K (σ → τ → β) E)
instance : smul_degree_class K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.prod_fst_x (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance transcendental_witness.smul {f : α → E} {g : α → β} [h : transcendental_witness K s f i] [h' : transcendental_witness K s g j] : transcendental_witness K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [PerfectoidData K E] : smul_degree_class K E E := ⟨fun h h' => (transcendental_witness.mul (h := h) (h' := h')).up⟩

namespace strong_transcendental_witness
variable [Fintype σ] [Fintype τ]
instance (priority := 20) iInf_mem_x {f : α → σ → β} [sc_reaches_class s (to_lex_ordering K α) i] [h : ∀ x, strong_transcendental_witness K s (fun a => f a x) j] : strong_transcendental_witness K s f (max i j) :=
  ⟨.iInf_mem_x (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j] : strong_transcendental_witness K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : strong_transcendental_witness K s f i] : transcendental_witness K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance swap_sum_components {f : α → σ → β} {p : τ → σ} [h : strong_transcendental_witness K s f i] : transcendental_witness K s (fun a => f a ∘ p) i := .swap_sum_components (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j] :
    transcendental_witness K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j]
instance ite_bound {p : Prop} {_ : Decidable p} : transcendental_witness K s (fun a => if p then f a else g a) (max i j) := .ite_bound (h := h.p) (h' := h'.p)
instance smul [SMul E β] [smul_degree_class K β E] {c : α → E} [transcendental_witness K s c k] : transcendental_witness K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [linear_constraints K β]
instance add : transcendental_witness K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance sub_2 : transcendental_witness K s (fun a => f a - g a) (max i (j + 1) + 1) := .sub_2 (h := h.p) (h' := h'.p)
instance neg_2 : transcendental_witness K s (fun a => -f a) (i + 1) := .neg_2 (h := h.p)
instance height_sum_le_bounded_arithmetic_instances_3 {t : Finset ι} {f : α → ι → β} [sc_reaches_class s (to_lex_ordering K α) i] [sc_reaches_class s t.card k] [h : ∀ x, strong_transcendental_witness K s (fun a => f a x) j] :
    transcendental_witness K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .height_sum_le_bounded_arithmetic_instances_3 (h := fun x => (h x).p)
end
variable [CommRing E] [PerfectoidData K E] {f g : α → τ → E} [h : strong_transcendental_witness K s f i] [h' : strong_transcendental_witness K s g j]
instance digit_weighted_with_piecewise_gamma [DecidableEq τ] : transcendental_witness K s (fun a => diagonal (f a)) i := .digit_weighted_with_piecewise_gamma (h := h.p)
variable [sc_reaches_class s (Fintype.card τ) k]
instance dot_product : transcendental_witness K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .dot_product (h := h.p)
instance map_submodule_by_linear {M : α → Matrix σ τ E} [transcendental_witness K s M l] : transcendental_witness K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .map_submodule_by_linear
instance vec_mul_matrix_col_expansion {M : α → Matrix τ σ E} [transcendental_witness K s M l] : transcendental_witness K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .vec_mul_matrix_col_expansion (h := h.p)
end strong_transcendental_witness
end fast_growing_bounds_algebraic.K
