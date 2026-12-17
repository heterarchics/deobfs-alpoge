module

public import Proofs.join_extension_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction

section tot
variable (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} [Fintype M] (v₀ : a.V)

private theorem extend_of {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → grid_pair)
    (z) : (a.tensor_X_extension v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.tensor_X_extension, Fintype.sum_sum_type]

private theorem tree_split_potential_decomposition (c : a.X v₀ → M) (Y : M → flat_instance_indexed_norm_entropy_fiber)
    (z : ∀ v, (a.extend_by_choice v₀ c Y).X v) : (a.extend_by_choice v₀ c Y).step_integral z = a.step_integral (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).w_is_grade_zero + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.extend_by_choice, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : flat_instance_indexed_norm_entropy_fiber := flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance (V := Empty) Unit Empty.elim

theorem trivial_T_is_one (x) : triv.T x = 1 := by simp [triv, flat_instance_indexed_norm_entropy_fiber.lift_mul_invariance]

theorem trivial_object_nonzero : triv.T ≠ 0 := fun h => by
  simpa [trivial_T_is_one] using congrFun h fun e => Empty.elim e

namespace theta_function_properties_trace_identities_and_valuation_bounds
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def delta_object (H : weighted_labeling_data) (K : Type) [Fintype K] : theta_function_properties_trace_identities_and_valuation_bounds H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : theta_function_properties_trace_identities_and_valuation_bounds H K') (Z : theta_function_properties_trace_identities_and_valuation_bounds H K) (h s : ℝ)

def bounded_factorial_instance : Bool → flat_instance_indexed_norm_entropy_fiber := Bool.rec triv (P.flat_instance_construction h h)

def eval_at_o : flat_instance_indexed_norm_entropy_fiber := ((delta_object H K ⊞ Z).flat_instance_construction h s).extend_by_choice .o (scaled_ker_projection (delta_object H K) Z h s .o) (bounded_factorial_instance P h)

def combined_object_right : flat_instance_indexed_norm_entropy_fiber := ((P.bound_two_a K ⊞ Z).flat_instance_construction h s).tensor_X_extension .o (scaled_ker_projection (P.bound_two_a K) Z h s .o) H.d

def construct_x_via_sum_rec (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (combined_object_right P Z h s).X v := Sum.rec (augmented_label.mk_state a b k x) β

def construct_x_via_option (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.flat_instance_construction h h).X v)) : ∀ v, (eval_at_o P Z h s).X v :=
  Sum.rec (augmented_label.mk_state a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem x_factorization_via_sum_rec (x : ∀ v, (combined_object_right P Z h s).X v) :
    ∃ a b k y β, x = construct_x_via_sum_rec P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fiber_product_construction l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem x_factorization_via_option (x : ∀ v, (eval_at_o P Z h s).X v) : ∃ a b k x' y, x = construct_x_via_option P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fiber_product_construction l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def extract_option_from_sum_rec (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.flat_instance_construction h h).X v) :=
  augmented_label.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def blank_if_flag (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (combined_object_right P Z h s).X v) : ∀ v, (eval_at_o P Z h s).X v :=
  construct_x_via_option P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (blank_if_flag (fun l => x (.inl (.fiber_product_construction l))) fun l => x (.inr l))
    (extract_option_from_sum_rec P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.fiber_product_construction l))) fun l => x (.inr l))

theorem split_of_constructor (a b k x β) : split P Z h s (construct_x_via_sum_rec P Z h s a b k x β) =
    construct_x_via_option P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blank_if_flag x β) (extract_option_from_sum_rec P Z h a b x β) :=
  rfl

theorem split_is_local_flat_instance_combinatorics_3 : Loc (combined_object_right P Z h s) (eval_at_o P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.fiber_product_construction l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.fiber_product_construction l)) rfl)

theorem split_map_injective : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := x_factorization_via_sum_rec P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := x_factorization_via_sum_rec P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, blank_if_flag x β l = blank_if_flag x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.fiber_product_construction l)), e (.inr ⟨true, .fiber_product_construction l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have h_last_7 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [blank_if_flag] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (h_last_7 l).1
  obtain rfl : β = β' := funext fun l => (h_last_7 l).2
  rfl

open Classical in
theorem T_of_constructor (a b k x β) : (combined_object_right P Z h s).T (construct_x_via_sum_rec P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.bound_two_a K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem T_summand_some {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (augmented_label.mk_state a' b' k' x' v)) :
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun m => (bounded_factorial_instance P h m).X) true (bounded_factorial_instance P h true).T
      (fun p => construct_x_via_option P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (t_expansion (i := true) (x := augmented_label.mk_state a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem T_summand_none {a b k x y} (hy : ∀ v, y v = none) :
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun m => (bounded_factorial_instance P h m).X) false (bounded_factorial_instance P h false).T
      (fun p => construct_x_via_option P Z h s a b k x y (.inr p)) = 1 :=
  (t_expansion (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (trivial_T_is_one _)

theorem T_of (a b k x y) : (eval_at_o P Z h s).T (construct_x_via_option P Z h s a b k x y) = (delta_object H K ⊞ Z).T a b k x *
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun m => (bounded_factorial_instance P h m).X) a.isLeft (bounded_factorial_instance P h a.isLeft).T
      fun p => construct_x_via_option P Z h s a b k x y (.inr p) :=
  rfl

theorem nonzero_T_classification {a b k x y} (hx : (eval_at_o P Z h s).T (construct_x_via_option P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (augmented_label.mk_state a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := nonzero_reindex_concentrated h2
    obtain ⟨a', b', k', x'', rfl⟩ := augmented_label.state_surjective x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (nonzero_reindex_concentrated h2).1 true v fun e => Bool.noConfusion e⟩

theorem split_inl_case (a b k' k x) :
    split P Z h s (construct_x_via_sum_rec P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      construct_x_via_option P Z h s (.inl ()) (.inl k) k H.blank fun v => some (augmented_label.mk_state a b k' x v) := by
  rw [split_of_constructor]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem split_inr_case (a b k x) :
    split P Z h s (construct_x_via_sum_rec P Z h s (.inr a) (.inr b) k x fun _ => false) =
      construct_x_via_option P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_of_constructor]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem nonzero_T_split_surjection (x) (hx : (eval_at_o P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (construct_x_via_sum_rec P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (construct_x_via_sum_rec P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := x_factorization_via_option P Z h s x
  rcases nonzero_T_classification P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_inl_case, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [split_inr_case, funext hy]⟩

theorem nonzero_T_constructor_surjection (x) (hx : (combined_object_right P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = construct_x_via_sum_rec P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = construct_x_via_sum_rec P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := x_factorization_via_sum_rec P Z h s x
  rw [T_of_constructor] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem T_preserved_inl (a b k' k x) :
    (combined_object_right P Z h s).T (construct_x_via_sum_rec P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (eval_at_o P Z h s).T
        (split P Z h s (construct_x_via_sum_rec P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [T_of_constructor, split_inl_case, T_of]
  simp [T_summand_some P Z h s (y := fun v => some (augmented_label.mk_state a b k' x v)) fun _ => rfl, theta_function_properties_trace_identities_and_valuation_bounds.add]

theorem T_preserved_inr (a b k x) :
    (combined_object_right P Z h s).T (construct_x_via_sum_rec P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (eval_at_o P Z h s).T (split P Z h s (construct_x_via_sum_rec P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [T_of_constructor, split_inr_case, T_of]
  simp [T_summand_none P Z h s (y := fun _ => none) fun _ => rfl, theta_function_properties_trace_identities_and_valuation_bounds.add]

theorem T_eq_T_of_split_flat_instance_combinatorics_3 (x) : (combined_object_right P Z h s).T x = (eval_at_o P Z h s).T (split P Z h s x) := by
  by_cases hx : (combined_object_right P Z h s).T x = 0
  · by_contra kernel_nonzero
    rw [hx] at kernel_nonzero
    rcases nonzero_T_split_surjection P Z h s _ (Ne.symm kernel_nonzero) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := split_map_injective P Z h s e <;> simp_all [T_preserved_inl, T_preserved_inr]
  rcases nonzero_T_constructor_surjection P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [T_preserved_inl P Z h s a b k' k y, T_preserved_inr P Z h s a b k y]

theorem of_construction_flat_instance_combinatorics_3 (a b k x y) : (eval_at_o P Z h s).step_integral (construct_x_via_option P Z h s a b k x y) =
    (delta_object H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.flat_instance_construction h h).wt v) := by
  have : IsEmpty (bounded_factorial_instance P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (bounded_factorial_instance P h m).w_is_grade_zero = 0 := fun m => by cases m <;> rfl
  refine (tree_split_potential_decomposition ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (bounded_factorial_instance P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (eval_state_with_weight (delta_object H K ⊞ Z) h s a b k x)

theorem eq_of_split (x) (hx : (combined_object_right P Z h s).T x ≠ 0) :
    (combined_object_right P Z h s).step_integral x = (eval_at_o P Z h s).step_integral (split P Z h s x) := by
  rcases nonzero_T_constructor_surjection P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.flat_instance_construction h h).wt v (augmented_label.mk_state a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (eval_state_with_weight P h h a b k' y)
    refine ((extend_of ..).trans (eval_state_with_weight _ h s _ _ k y)).trans ?_
    rw [split_inl_case, of_construction_flat_instance_combinatorics_3]
    simp [hP, H.wt_blank_zero, bound_two_a, delta_object]
  · refine ((extend_of ..).trans (eval_state_with_weight _ h s _ _ k y)).trans ?_
    rw [split_inr_case, of_construction_flat_instance_combinatorics_3]
    simp

theorem mutual_flat_instance_combinatorics_3 : (combined_object_right P Z h s).structure_dominance_transitive_closure (eval_at_o P Z h s) ∧ (eval_at_o P Z h s).structure_dominance_transitive_closure (combined_object_right P Z h s) :=
  bijective_local_map_implies_iso _ (split_is_local_flat_instance_combinatorics_3 P Z h s) (split_map_injective P Z h s) (T_eq_T_of_split_flat_instance_combinatorics_3 P Z h s)
    (fun x hx => (nonzero_T_split_surjection P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (eq_of_split P Z h s)

end theta_function_properties_trace_identities_and_valuation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
