import Proofs.monotone_bound_predicates_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
open Filter
def eventually_at_top_filter (P : ℕ → Prop) : bound_predicate := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def is_mvpolynomial_family {α : Type} (b f : α → ℝ) : bound_predicate := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def shift_two (X : ℕ) : ℝ := X + 2
def bounded_commuting_family {α : Type} (b : α → ℝ) (f : α → ℕ) : bound_predicate := is_mvpolynomial_family b fun x => f x
variable [Sc] {S : bound_predicate} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem eventually_at_top_implies (h : ∀ᶠ c in atTop, P c) : root_system_parameters (eventually_at_top_filter P) 0 theta_function_properties_trace_identities_and_valuation_bounds P := .of_exists_and_bound h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem le_ackermann_growth_bounds_4 (h : ∀ᶠ c in atTop, P c) : root_system_parameters (eventually_at_top_filter P) 0 theta_function_properties_trace_identities_and_valuation_bounds fun a => ∀ c ≥ a, P c := .of_exists_and_bound (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem equiv_extension_preserves_injectivity {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : root_system_parameters (eventually_at_top_filter fun c => ∀ e ≤ n, P e c) 0 theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ e ≤ n, P e c :=
  eventually_at_top_implies ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem exists_implies_eventually_at_top (h : ∃ c, P c) : root_system_parameters (eventually_at_top_filter P) 0 theta_function_properties_trace_identities_and_valuation_bounds P := .of_exists_and_bound h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace shift_le_out
instance eventually_at_top_conj_instance [shift_le_out S (eventually_at_top_filter P) i] [shift_le_out S (eventually_at_top_filter Q) j] : shift_le_out S (eventually_at_top_filter fun c => P c ∧ Q c) (Nat.add i j) :=
  tower_step_of_pointwise (T := (eventually_at_top_filter P).tower_le_prod (eventually_at_top_filter Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance ge_threshold_instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (eventually_at_top_filter fun c => n ≤ c) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds n) fun _ h _ m => le_trans h m
instance gt_threshold_instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n.succ) i] : shift_le_out S (eventually_at_top_filter fun c => n < c) i := ge_threshold_instance
instance bounded_conjunction_instance {P : ℕ → ℕ → Prop} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] [y : ∀ e, shift_le_out (S.tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds e)) (eventually_at_top_filter (P e)) j] :
    shift_le_out S (eventually_at_top_filter fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (bound_A_monotone i R), le_trans l (x.le R h)⟩ c ((shift_add_growth_bound_predicates j i R).ge.trans m)⟩
instance big_o_to_exp_bound_instance {f : ℝ → ℝ} [shift_le_out S (is_mvpolynomial_family (· + 2) f) i] : shift_le_out S (eventually_at_top_filter fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  tower_step_of_pointwise (T := is_mvpolynomial_family (· + 2) f) fun _ h _ m x l => (is_mvpolynomial_family (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance big_o_nat_le_poly {u : ℕ → ℕ} [shift_le_out S (bounded_commuting_family (↑) u) i] : shift_le_out S (eventually_at_top_filter fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  tower_step_of_pointwise (T := bounded_commuting_family (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((bounded_commuting_family (↑) u).mono h m X (by exact_mod_cast l))
instance big_o_nat_le_shifted_poly {u : ℕ → ℕ} [shift_le_out S (bounded_commuting_family shift_two u) i] : shift_le_out S (eventually_at_top_filter fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  tower_step_of_pointwise (T := bounded_commuting_family shift_two u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((bounded_commuting_family shift_two u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [shift_two] at this; exact_mod_cast this
theorem abs_le_bound_is_big_o (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : shift_le_out S (is_mvpolynomial_family b f) 2 :=
  tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (1 : ℕ)) fun _ l => (is_mvpolynomial_family b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance big_o_add_bounded_arithmetic_instances_3 [shift_le_out S (is_mvpolynomial_family b f) i] [shift_le_out S (is_mvpolynomial_family b g) j] : shift_le_out S (is_mvpolynomial_family b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  tower_step_of_pair (T := is_mvpolynomial_family b f) (U := is_mvpolynomial_family b g) fun R h h' => (is_mvpolynomial_family b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (nat_poly_bound_growth_bound_predicates R).2.2
instance big_o_mul_bounded_arithmetic_instances_3 [shift_le_out S (is_mvpolynomial_family b f) i] [shift_le_out S (is_mvpolynomial_family b g) j] : shift_le_out S (is_mvpolynomial_family b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  tower_step_of_pair (T := is_mvpolynomial_family b f) (U := is_mvpolynomial_family b g) fun R h h' => (is_mvpolynomial_family b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (nat_poly_bound_growth_bound_predicates R).1
instance big_o_pow_bounded_arithmetic_instances_3 [shift_le_out S (is_mvpolynomial_family b f) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) j] : shift_le_out S (is_mvpolynomial_family b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  tower_step_of_pair (T := is_mvpolynomial_family b f) (U := theta_function_properties_trace_identities_and_valuation_bounds n) fun R h h' => (is_mvpolynomial_family b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (nat_poly_bound_growth_bound_predicates R).2.1)
instance big_o_id [h : shift_le_out S (bounded_commuting_family b u) i] : shift_le_out S (is_mvpolynomial_family b fun x => u x) i := h
instance identity_is_big_o : shift_le_out S (is_mvpolynomial_family (· + 2) fun x : ℝ => x) 2 := abs_le_bound_is_big_o fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance const_is_big_o {a : ℝ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i] : shift_le_out S (is_mvpolynomial_family b fun _ => a) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem big_o_transfer_eq [h : shift_le_out S (is_mvpolynomial_family b f) i] (e : ∀ x, (u x : ℝ) = f x) : shift_le_out S (bounded_commuting_family b u) i := (congrArg (fun f => shift_le_out S (is_mvpolynomial_family b f) i) (funext e)).mpr h
theorem big_o_mono_bounded_arithmetic_instances_3 [shift_le_out S (bounded_commuting_family b v) i] (e : ∀ x, u x ≤ v x) : shift_le_out S (bounded_commuting_family b u) i := tower_step_of_pointwise (T := bounded_commuting_family b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance nat_big_o_add [shift_le_out S (bounded_commuting_family b u) i] [shift_le_out S (bounded_commuting_family b v) j] : shift_le_out S (bounded_commuting_family b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  big_o_transfer_eq (h := big_o_add_bounded_arithmetic_instances_3) fun _ => Nat.cast_add _ _
instance nat_big_o_mul [shift_le_out S (bounded_commuting_family b u) i] [shift_le_out S (bounded_commuting_family b v) j] : shift_le_out S (bounded_commuting_family b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  big_o_transfer_eq (h := big_o_mul_bounded_arithmetic_instances_3) fun _ => Nat.cast_mul _ _
instance nat_big_o_pow [shift_le_out S (bounded_commuting_family b u) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) j] : shift_le_out S (bounded_commuting_family b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  big_o_transfer_eq (h := big_o_pow_bounded_arithmetic_instances_3) fun _ => Nat.cast_pow _ _
instance nat_big_o_sub [shift_le_out S (bounded_commuting_family b u) i] : shift_le_out S (bounded_commuting_family b fun x => u x - v x) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => Nat.sub_le _ _
instance nat_big_o_div [shift_le_out S (bounded_commuting_family b u) i] : shift_le_out S (bounded_commuting_family b fun x => u x / v x) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => Nat.div_le_self _ _
instance big_o_max_of_sum [shift_le_out S (bounded_commuting_family b fun x => u x + v x) i] : shift_le_out S (bounded_commuting_family b fun x => max (u x) (v x)) i :=
  big_o_mono_bounded_arithmetic_instances_3 (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance nat_cast_is_O_two : shift_le_out S (bounded_commuting_family (↑) fun X : ℕ => X) 2 := abs_le_bound_is_big_o fun X _ => (Nat.abs_cast X).le
instance nat_is_O_two : shift_le_out S (bounded_commuting_family shift_two fun X : ℕ => X) 2 := abs_le_bound_is_big_o fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance big_o_const_of_const [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (bounded_commuting_family b fun _ => n) i := const_is_big_o
instance big_o_forall_le_pow {f : ℝ → ℝ} [shift_le_out S (is_mvpolynomial_family (fun x => x) f) i] : shift_le_out S (eventually_at_top_filter fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  tower_step_of_pointwise (T := is_mvpolynomial_family (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((is_mvpolynomial_family (fun x => x) f).mono h m x l)
instance identity_is_O_two : shift_le_out S (is_mvpolynomial_family (fun x => x) fun x : ℝ => x) 2 := abs_le_bound_is_big_o fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem big_o_congr_fun_eq [h : shift_le_out S (is_mvpolynomial_family b g) i] (e : ∀ x, f x = g x) : shift_le_out S (is_mvpolynomial_family b f) i := funext e ▸ h
instance big_o_neg_bounded_arithmetic_instances_3 [shift_le_out S (is_mvpolynomial_family b f) i] : shift_le_out S (is_mvpolynomial_family b fun x => -f x) i := tower_step_of_pointwise (T := is_mvpolynomial_family b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance big_o_sub_via_add_neg [shift_le_out S (is_mvpolynomial_family b fun x => f x + -g x) i] : shift_le_out S (is_mvpolynomial_family b fun x => f x - g x) i := big_o_congr_fun_eq fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [shift_le_out S (is_mvpolynomial_family b fun x => p.eval (f x) + q.eval (f x)) i] : shift_le_out S (is_mvpolynomial_family b fun x => (p + q).eval (f x)) i := big_o_congr_fun_eq fun _ => eval_add
instance [shift_le_out S (is_mvpolynomial_family b fun x => p.eval (f x) * q.eval (f x)) i] : shift_le_out S (is_mvpolynomial_family b fun x => (p * q).eval (f x)) i := big_o_congr_fun_eq fun _ => eval_mul
instance [shift_le_out S (is_mvpolynomial_family b fun x => p.eval (f x) ^ n) i] : shift_le_out S (is_mvpolynomial_family b fun x => (p ^ n).eval (f x)) i := big_o_congr_fun_eq fun _ => eval_pow _
instance [shift_le_out S (is_mvpolynomial_family b f) i] : shift_le_out S (is_mvpolynomial_family b fun x => X.eval (f x)) i := big_o_congr_fun_eq fun _ => eval_X
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i] : shift_le_out S (is_mvpolynomial_family b fun x => (C a).eval (f x)) i := big_o_congr_fun_eq (h := const_is_big_o) fun _ => eval_C
instance : shift_le_out S (is_mvpolynomial_family b fun x => (1 : ℝ[X]).eval (f x)) 2 := big_o_congr_fun_eq (h := const_is_big_o) fun _ => eval_one
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (is_mvpolynomial_family b fun x => (n : ℝ[X]).eval (f x)) i := big_o_congr_fun_eq (h := const_is_big_o) fun _ => eval_natCast
instance [n.AtLeastTwo] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (is_mvpolynomial_family b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  big_o_congr_fun_eq (g := fun _ => n) (h := const_is_big_o) fun _ => eval_natCast
instance [shift_le_out S (bounded_commuting_family b fun x => r.eval (u x) + s.eval (u x)) i] : shift_le_out S (bounded_commuting_family b fun x => (r + s).eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => eval_add.le
instance [shift_le_out S (bounded_commuting_family b fun x => r.eval (u x) * s.eval (u x)) i] : shift_le_out S (bounded_commuting_family b fun x => (r * s).eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => eval_mul.le
instance [shift_le_out S (bounded_commuting_family b fun x => r.eval (u x) ^ n) i] : shift_le_out S (bounded_commuting_family b fun x => (r ^ n).eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => (eval_pow _).le
instance [shift_le_out S (bounded_commuting_family b u) i] : shift_le_out S (bounded_commuting_family b fun x => X.eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 fun _ => eval_X.le
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (bounded_commuting_family b fun x => (C n).eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 (v := fun _ => n) fun _ => eval_C.le
instance : shift_le_out S (bounded_commuting_family b fun x => (1 : ℕ[X]).eval (u x)) 2 := big_o_mono_bounded_arithmetic_instances_3 (v := fun _ => 1) fun _ => eval_one.le
instance [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (bounded_commuting_family b fun x => (n : ℕ[X]).eval (u x)) i := big_o_mono_bounded_arithmetic_instances_3 (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds n) i] : shift_le_out S (bounded_commuting_family b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  big_o_mono_bounded_arithmetic_instances_3 (v := fun _ => n) fun _ => eval_natCast.le
end
instance ultrafilter_prod {g : ℕ → ℕ} {a : ℕ} [shift_le_out S (bounded_commuting_family shift_two g) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (max n a)) j] :
    shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .of_exists_and_bound fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := tower_step_of_pair (T := bounded_commuting_family shift_two g)
    (U := theta_function_properties_trace_identities_and_valuation_bounds (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [shift_two] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (pow_le_pow_bound (by have := (nat_poly_bound_growth_bound_predicates R).2.2; omega) (pow_le_pow_bound le_rfl (le_of_max_le_left h'))))⟩)
end shift_le_out
def rho_structure (f : ℕ → ℕ) : Prop := root_system_parameters (eventually_at_top_filter fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def domain_conditions (f : ℕ → ℕ) : Prop := root_system_parameters (eventually_at_top_filter fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace rho_structure
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : rho_structure fun _ => n := exists_implies_eventually_at_top ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem identity_is_polynomial_growth : rho_structure fun X => X := exists_implies_eventually_at_top ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : rho_structure u) (h' : rho_structure v) : rho_structure fun X => u X * v X := let ⟨c, a⟩ := h.exists_witness_bounded_search_witness; let ⟨d, b⟩ := h'.exists_witness_bounded_search_witness
  exists_implies_eventually_at_top ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : rho_structure u) : rho_structure fun X => u X ^ n := let ⟨c, a⟩ := h.exists_witness_bounded_search_witness
  exists_implies_eventually_at_top ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : rho_structure u) (h' : rho_structure v) : rho_structure fun X => u X + v X := let ⟨c, a⟩ := h.exists_witness_bounded_search_witness; let ⟨d, b⟩ := h'.exists_witness_bounded_search_witness
  exists_implies_eventually_at_top ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end rho_structure

end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber
