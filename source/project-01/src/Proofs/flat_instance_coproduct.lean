module

public import Proofs.join_extension_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction

section tot
variable (a : flat_instance_indexed_norm_entropy_fiber) {M : Type} [Fintype M] (v₀ : a.V)

theorem extend_eval {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → grid_pair) (z) :
    (a.flat_glue_vertex v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  have : (a.flat_glue_vertex v₀ c q).step_integral z = (∑ v, a.wt v (z (.inl v)) + ∑ _p : Q, 0) + a.kronecker_delta_index :=
    congrArg (· + a.kronecker_delta_index) (Fintype.sum_sum_type _)
  simpa [flat_instance_indexed_norm_entropy_fiber.step_integral] using this

theorem eval_real_extension_additive (g : a.X v₀ → ℝ) (x) : (a.add_vertex_weight v₀ g).step_integral x = a.step_integral x + g (x v₀) := by
  have : (a.add_vertex_weight v₀ g).step_integral x = ∑ v : a.V, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.kronecker_delta_index := by
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq']
  simp only [mem_univ, ite_true, flat_instance_indexed_norm_entropy_fiber.step_integral]
  ring

theorem eval_general_decomposition (c : a.X v₀ → M) (Y : M → flat_instance_indexed_norm_entropy_fiber) (z) : (a.extend_by_choice v₀ c Y).step_integral z =
    a.step_integral (fun v => z (.inl v)) + (Y (c (z (.inl v₀)))).kronecker_delta_index +
      ∑ m, ∑ v, Option.elim (z (.inr ⟨m, v⟩)) 0 ((Y m).wt v) := by
  have : (a.extend_by_choice v₀ c Y).step_integral z =
      (∑ v : a.V, (a.wt v (z (.inl v)) + if h : v = v₀ then (Y (c (h ▸ z (.inl v)))).kronecker_delta_index else 0) +
        ∑ p : Σ m, (Y m).V, Option.elim (z (.inr p)) 0 ((Y p.1).wt p.2)) + a.kronecker_delta_index := by
    refine (congrArg (· + a.kronecker_delta_index) (Fintype.sum_sum_type _)).trans ?_
    congr!
  rw [this, sum_add_distrib, Finset.sum_dite_eq', Fintype.sum_sigma]
  simp only [mem_univ, ite_true, flat_instance_indexed_norm_entropy_fiber.step_integral]
  ring
end tot

def triv : flat_instance_indexed_norm_entropy_fiber := flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero (V := Empty) Unit Empty.elim

theorem trivial_T_is_one (x) : triv.T x = 1 := by simp [triv, flat_instance_indexed_norm_entropy_fiber.mem_and_inv_mem_implies_reduction_nonzero]

theorem trivial_T_nonzero : triv.T ≠ 0 := fun h => one_ne_zero ((trivial_T_is_one fun u : Empty => u.elim).symm.trans (congrFun h _))

namespace cost_structure
variable {H : weighted_labeling_data} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def delta_object (H : weighted_labeling_data) (K : Type) [Fintype K] : cost_structure H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : cost_structure H K') (Z : cost_structure H K) (h s : ℝ)

def factorization_into_roots : Bool → flat_instance_indexed_norm_entropy_fiber := Bool.rec triv (P.flat_instance_construction h h)

def valuation_comap_exists_bound : flat_instance_indexed_norm_entropy_fiber := ((delta_object H K ⊞ Z).flat_instance_construction h s).extend_by_choice .o (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s .o) (factorization_into_roots P h)

def combined_object_right : flat_instance_indexed_norm_entropy_fiber := ((P.primrec_double K ⊞ Z).flat_instance_construction h s).flat_glue_vertex .o (approximation_step_frobenius_approximation_convergence (P.primrec_double K) Z h s .o) H.d

def X_characterization_flat_instance_combinatorics_2 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, (combined_object_right P Z h s).X v := Sum.rec (augmented_label.augmented_label_family_mkv a b k x) β

def X_characterization_flat_instance_combinatorics_3 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l) (y : ∀ v, Option ((P.flat_instance_construction h h).X v)) :
    ∀ v, (valuation_comap_exists_bound P Z h s).X v :=
  Sum.rec (augmented_label.augmented_label_family_mkv a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem X_exists_decomposition_flat_instance_combinatorics_2 (x : ∀ v, (combined_object_right P Z h s).X v) : ∃ a b k y β, x = X_characterization_flat_instance_combinatorics_2 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fiber_product_construction l)), fun l => x (.inr l), by
    funext v; rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem X_exists_decomposition_flat_instance_combinatorics_3 (x : ∀ v, (valuation_comap_exists_bound P Z h s).X v) : ∃ a b k x' y, x = X_characterization_flat_instance_combinatorics_3 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.fiber_product_construction l)), fun v => x (.inr ⟨true, v⟩), by
    funext v
    rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩
    exacts [rfl, rfl, rfl, rfl, v.elim, rfl]⟩

def optional_X_extraction (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.flat_instance_construction h h).X v) :=
  augmented_label.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2)) fun l => if β l then some (x l) else none

def conditional_override (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l := fun l => if β l then H.blank l else x l

def split (x : ∀ v, (combined_object_right P Z h s).X v) : ∀ v, (valuation_comap_exists_bound P Z h s).X v :=
  X_characterization_flat_instance_combinatorics_3 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z))) (x (.inl .t))
    (conditional_override (fun l => x (.inl (.fiber_product_construction l))) fun l => x (.inr l))
    (optional_X_extraction P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.fiber_product_construction l))) fun l => x (.inr l))

theorem split_of_mk (a b k x β) : split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s a b k x β) =
    X_characterization_flat_instance_combinatorics_3 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (conditional_override x β) (optional_X_extraction P Z h a b x β) := rfl

theorem split_is_local_flat_instance_combinatorics_2 : Loc (combined_object_right P Z h s) (valuation_comap_exists_bound P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ e
  · exact congrArg (Sum.map (fun _ => ()) id) (e (.inl .o) rfl)
  · exact congrArg (Sum.map Prod.snd id) (e (.inl .z) rfl)
  · exact e (.inl .t) rfl
  · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then H.blank l else x) (e (.inr l) rfl)
      (e (.inl (.fiber_product_construction l)) rfl)
  · exact v.elim
  · rcases v with _ | _ | _ | l
    · exact congrArg Sum.getLeft? (e (.inl .o) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1)) (e (.inl .z) rfl)
    · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2)) (e (.inl .z) rfl)
    · exact congrArg₂ (fun (β : Bool) (x : H.X l) => if β then some x else none) (e (.inr l) rfl)
        (e (.inl (.fiber_product_construction l)) rfl)

theorem split_function_injective : Function.Injective (split P Z h s) := by
  intro x x' e
  obtain ⟨a, b, k, x, β, rfl⟩ := X_exists_decomposition_flat_instance_combinatorics_2 P Z h s x
  obtain ⟨a', b', k', x', β', rfl⟩ := X_exists_decomposition_flat_instance_combinatorics_2 P Z h s x'
  have a1 : a.map (fun _ => ()) id = a'.map (fun _ => ()) id := congrFun e (.inl .o)
  have a2 : a.getLeft? = a'.getLeft? := congrFun e (.inr ⟨true, .o⟩)
  have box_power : b.map (·.2) id = b'.map (·.2) id := congrFun e (.inl .z)
  have box_scalar_multiple : b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) := congrFun e (.inr ⟨true, .z⟩)
  have card_le_two_pow_threshold : b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) := congrFun e (.inr ⟨true, .t⟩)
  have nat_index_eq : k = k' := congrFun e (.inl .t)
  have x1 : ∀ l, β l = β' l ∧ x l = x' l := fun l => by
    have e1 : (if β l then H.blank l else x l) = if β' l then H.blank l else x' l := congrFun e (.inl (.fiber_product_construction l))
    have e2 : (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
      congrFun e (.inr ⟨true, .fiber_product_construction l⟩)
    cases h1 : β l <;> cases h2 : β' l <;> simp_all
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | b <;> rcases b' with ⟨⟨_, _⟩, _⟩ | b' <;> simp_all
  obtain rfl : β = β' := funext fun l => (x1 l).1
  obtain rfl : x = x' := funext fun l => (x1 l).2
  rw [nat_index_eq]

open Classical in
theorem source_T_of_mk (a b k x β) : (combined_object_right P Z h s).T (X_characterization_flat_instance_combinatorics_2 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.primrec_double K ⊞ Z).T a b k x else 0 := by
  exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem target_T_some_case {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (augmented_label.augmented_label_family_mkv a' b' k' x' v)) :
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun m => (factorization_into_roots P h m).X) true (factorization_into_roots P h true).T (fun p => X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y (.inr p)) =
      P.T a' b' k' x' :=
  eval_composition_law (X := fun m => (factorization_into_roots P h m).X) (i := true) (x := augmented_label.augmented_label_family_mkv a' b' k' x')
    (by rintro (_ | _) l hj; exacts [l.elim, absurd rfl hj]) hy

theorem target_T_none_case {a b k x y} (hy : ∀ v, y v = none) :
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun m => (factorization_into_roots P h m).X) false (factorization_into_roots P h false).T (fun p => X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y (.inr p)) = 1 :=
  (eval_composition_law (x := fun e : Empty => e.elim) (by rintro (_ | _) l hj; exacts [absurd rfl hj, hy l])
    fun e : Empty => e.elim).trans (trivial_T_is_one _)

theorem target_T_formula (a b k x y) : (valuation_comap_exists_bound P Z h s).T (X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y) = (delta_object H K ⊞ Z).T a b k x *
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber (X := fun m => (factorization_into_roots P h m).X) a.isLeft (factorization_into_roots P h a.isLeft).T fun p => X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y (.inr p) :=
  rfl

theorem target_T_nonzero_classification {a b k x y} (hx : (valuation_comap_exists_bound P Z h s).T (X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧ ∃ a' b' k' x', ∀ v, y v = some (augmented_label.augmented_label_family_mkv a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  classical
  rw [target_T_formula] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := nonzero_embedding_characterization (right_ne_zero_of_mul hx)
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h1).1
    obtain ⟨-, y', hy, -⟩ := h2
    obtain ⟨a', b', k', x', rfl⟩ := augmented_label.exists_sublist_covering y'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl, fun v => h2.1 true v (by simp)⟩

theorem split_inl_true_case (a b k' k x) : split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    X_characterization_flat_instance_combinatorics_3 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (augmented_label.augmented_label_family_mkv a b k' x v) := by
  rw [split_of_mk]
  congr 1
  funext v
  cases v <;> rfl

theorem split_inr_false_case (a b k x) : split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    X_characterization_flat_instance_combinatorics_3 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [split_of_mk]
  congr 1
  funext v
  cases v <;> rfl

theorem target_nonzero_factorization (x) (hx : (valuation_comap_exists_bound P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, x, y, rfl⟩ := X_exists_decomposition_flat_instance_combinatorics_3 P Z h s x
  rcases target_T_nonzero_classification P Z h s hx with ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [split_inl_true_case, funext hy]⟩
  · exact .inr ⟨a', b', k, x, by rw [split_inr_false_case, funext hy]⟩

theorem source_nonzero_factorization (x) (hx : (combined_object_right P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = X_characterization_flat_instance_combinatorics_2 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = X_characterization_flat_instance_combinatorics_2 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  classical
  obtain ⟨a, b, k, x, β, rfl⟩ := X_exists_decomposition_flat_instance_combinatorics_2 P Z h s x
  rw [source_T_of_mk] at hx
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hx
  obtain rfl : β = fun _ => a.isLeft := funext h1
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := (ite_ne_right_iff.1 h2).1
    exact .inl ⟨_, _, _, _, _, rfl⟩
  · exact absurd rfl h2
  · exact absurd rfl h2
  · exact .inr ⟨_, _, _, _, rfl⟩

theorem T_preserved_inl_true (a b k' k x) : (combined_object_right P Z h s).T (X_characterization_flat_instance_combinatorics_2 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
    (valuation_comap_exists_bound P Z h s).T (split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [split_inl_true_case, target_T_formula, source_T_of_mk]
  exact Eq.trans (by simp) (congrArg _ (target_T_some_case P Z h s fun _ => rfl).symm)

theorem T_preserved_inr_false (a b k x) : (combined_object_right P Z h s).T (X_characterization_flat_instance_combinatorics_2 P Z h s (.inr a) (.inr b) k x fun _ => false) =
    (valuation_comap_exists_bound P Z h s).T (split P Z h s (X_characterization_flat_instance_combinatorics_2 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [split_inr_false_case, target_T_formula, source_T_of_mk]
  exact Eq.trans (by simp) (congrArg _ (target_T_none_case P Z h s fun _ => rfl).symm)

theorem T_eq_T_of_split_flat_instance_combinatorics_2 (x) : (combined_object_right P Z h s).T x = (valuation_comap_exists_bound P Z h s).T (split P Z h s x) := by
  by_cases h1 : (combined_object_right P Z h s).T x = 0
  · by_contra kernel_nonzero
    rcases target_nonzero_factorization P Z h s _ fun h2 => kernel_nonzero (h1.trans h2.symm) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩
    · exact kernel_nonzero (split_function_injective P Z h s e ▸ T_preserved_inl_true P Z h s a b k' k y)
    · exact kernel_nonzero (split_function_injective P Z h s e ▸ T_preserved_inr_false P Z h s a b k y)
  · rcases source_nonzero_factorization P Z h s x h1 with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
    exacts [T_preserved_inl_true P Z h s a b k' k y, T_preserved_inr_false P Z h s a b k y]

theorem of_construction_flat_instance_combinatorics_2 (a b k x y) : (valuation_comap_exists_bound P Z h s).step_integral (X_characterization_flat_instance_combinatorics_3 P Z h s a b k x y) =
    (delta_object H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.flat_instance_construction h h).wt v) := by
  have h0 : ∀ m, (factorization_into_roots P h m).kronecker_delta_index = 0 := by rintro (_ | _) <;> rfl
  refine (eval_general_decomposition _ _ _ _ _).trans ?_
  rw [h0, add_zero, Fintype.sum_bool, ← cost_evaluation_formula (delta_object H K ⊞ Z) h s a b k x]
  congr 1
  exact add_eq_left.2 (Fintype.sum_empty (ι := Empty) _)

theorem eq_of_split_nonzero (x) (hx : (combined_object_right P Z h s).T x ≠ 0) : (combined_object_right P Z h s).step_integral x = (valuation_comap_exists_bound P Z h s).step_integral (split P Z h s x) := by
  refine (extend_eval _ _ _ _ _).trans ?_
  rcases source_nonzero_factorization P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · rw [split_inl_true_case, of_construction_flat_instance_combinatorics_2]
    refine (cost_evaluation_formula (P.primrec_double K ⊞ Z) h s _ _ _ _).trans ?_
    have := cost_evaluation_formula P h h a b k' y
    simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, add_zero] at this
    simp [H.wt_blank_zero, this]
  · rw [split_inr_false_case, of_construction_flat_instance_combinatorics_2]
    refine (cost_evaluation_formula (P.primrec_double K ⊞ Z) h s _ _ _ _).trans ?_
    simp

theorem mutual_flat_instance_combinatorics_2 : (combined_object_right P Z h s).structure_dominance_transitive_closure (valuation_comap_exists_bound P Z h s) ∧ (valuation_comap_exists_bound P Z h s).structure_dominance_transitive_closure (combined_object_right P Z h s) :=
  local_bijection_implies_symmetric_relation (split P Z h s) (split_is_local_flat_instance_combinatorics_2 P Z h s) (split_function_injective P Z h s) (T_eq_T_of_split_flat_instance_combinatorics_2 P Z h s)
    (fun x hx => by rcases target_nonzero_factorization P Z h s x hx with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ <;> exact ⟨_, e.symm⟩)
    (eq_of_split_nonzero P Z h s)

end cost_structure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
