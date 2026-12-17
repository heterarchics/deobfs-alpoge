module

public import Proofs.entropy_perturbation_bound
import Proofs.local_map_morphism

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem construction_y_bound (hs : 0 ≤ s) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l,
    ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : eval_subst_valuation (link_exists_lift s t u k).y ≤ s + 4 * R := by
  have hy : ∀ v, dist ((link_exists_lift s t u k).y v) (Sum.elim (fun _ => !₂[0, s]) (fun _ => 0) v) ≤ R := by
    rintro (l | l)
    · simpa [link_exists_lift, dist_eq_norm] using ht l
    · simpa [link_exists_lift, dist_eq_norm] using hu l
  have h2 : eval_subst_valuation (Sum.elim (fun _ : t.L => (!₂[0, s] : euclidean_plane)) fun _ : u.L => (0 : euclidean_plane)) ≤ eval_subst_valuation ![(!₂[0,
      s] : euclidean_plane), 0] :=
    convex_hull_monotone_indexed_norm_entropy_fiber_3 _ _ fun v => subset_convexHull ℝ _ (by rcases v with _ | _; exacts [⟨0,
        rfl⟩, ⟨1, rfl⟩])
  rw [length_two_points, dist_comm, flat_instance_coproduct_construction.dist_zero_point_eq_t hs] at h2
  have h1 : eval_subst_valuation (link_exists_lift s t u k).y ≤
      eval_subst_valuation (Sum.elim (fun _ : t.L => (!₂[0, s] : euclidean_plane)) fun _ : u.L => (0 : euclidean_plane)) + Real.pi * R :=
    approx_bound_indexed_norm_entropy_fiber _ _ hR hy
  linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hR]

omit [Fintype A] in
theorem weighted_family.sum_norm_bound {a : ι → weighted_family A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(block_diagonal_matrix_house_bound_infrastructure a).d
    o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  · simpa [weighted_family.block_diagonal_matrix_house_bound_infrastructure] using hR
  · exact h i l

variable (b : κ → weighted_family A) (a : ι → weighted_family A)

theorem transport_of_construction (s : ℝ) (m : Matrix κ ι ℚ) (z) : (onepoint_action s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (onepoint_action s b a fun _ _ => 1).T z := by
  simp only [onepoint_action, flat_instance_indexed_norm_entropy_fiber.up, link_exists_lift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
  rcases eq_or_ne (z (.inl none)) β.1 with hb | hb
  · rcases eq_or_ne (z (.inr none)) α.1 with ha | ha
    · rw [hb, ha]; split_ifs <;> ring
    · rw [weighted_family.bundle_T_vanishes_off_diagonal (z := fun l => z (.inr l)) ha]; ring
  · rw [weighted_family.bundle_T_vanishes_off_diagonal (z := fun l => z (.inl l)) hb]; ring

theorem matrix_reconstruction (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (onepoint_action s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (onepoint_action s b a fun _ _ => 1).T z = T z) :
    onepoint_action s b a m' = (onepoint_action s b a m).flat_set_T T := by
  have e : onepoint_action s b a m' = (onepoint_action s b a m).flat_set_T (onepoint_action s b a m').T := rfl
  rw [e]; congr 1; funext z; exact (transport_of_construction b a s m' z).trans (h z)

theorem product_construction_valuation_formula (s : ℝ) (m : Matrix κ ι ℚ) (z) : (onepoint_action s b a m).step_integral z =
    (weighted_family.block_diagonal_matrix_house_bound_infrastructure b).step_integral (fun l => z (.inl l)) + (weighted_family.block_diagonal_matrix_house_bound_infrastructure a).step_integral (fun l => z (.inr l)) - s * Real.log
        (Fintype.card A) := by
  exact (flat_instance_indexed_norm_entropy_fiber.valuation_of_shifted_locus _ _ z).trans ((congrArg (· + -(s * Real.log (Fintype.card A)))
    (bifunctor_section_eval _ _ _ _ z)).trans (by ring))

theorem zero_matrix_ex_zero : (onepoint_action s b a 0).ex F G = 0 := by
  exact flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G (funext fun z => by rw [transport_of_construction]; exact zero_mul _)

theorem ex_subadditivity (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (onepoint_action s b a (∑ j, m j)).ex F G ≤ ∑ j, (onepoint_action s b a (m j)).ex F G := by
  have hV : eval_subst_valuation (onepoint_action s b a 0).y ≤ G := by
    refine le_trans ?_ hG
    exact construction_y_bound hs _ _ (fun _ _ => 0) hR (weighted_family.sum_norm_bound hR hb) (weighted_family.sum_norm_bound hR ha)
  have e : onepoint_action s b a (∑ j, m j) = (onepoint_action s b a 0).flat_set_T (∑ j, (onepoint_action s b a (m j)).T) :=
    matrix_reconstruction b a s 0 _ _ fun z =>
      ((congrArg (· * _) (Matrix.sum_apply _ _ _ _)).trans (Finset.sum_mul _ _ _)).trans
        ((Finset.sum_congr rfl fun j _ => (transport_of_construction b a s (m j) z).symm).trans (Finset.sum_apply _
            _ _).symm)
  rw [e]
  exact flat_instance_indexed_norm_entropy_fiber.ex_sum_subadditivity F (onepoint_action s b a 0) _ h0 hV

theorem ex_monotone_row_col_partition [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι
    → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (onepoint_action s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (onepoint_action s b a m).ex F s
        := by
  obtain rfl : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let c : ∀ v, (onepoint_action s b a m).X v → M := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => default
  let S : Finset (onepoint_action s b a m).V := {.inl none, .inr none}
  have hc : (onepoint_action s b a m).consistent_coloring S c := by
    intro x hx u hu v boolean_component_weight
    have hm := h _ _ (left_ne_zero_of_mul ((transport_of_construction b a s m x).symm.trans_ne hx))
    have key : ∀ w ∈ S, w = .inl none ∨ w = .inr none := fun w hw =>
      (Finset.mem_insert.1 hw).imp_right Finset.mem_singleton.1
    rcases key u hu with rfl | rfl <;> rcases key v boolean_component_weight with rfl | rfl
    exacts [rfl, hm, hm.symm, rfl]
  have hV : s ≤ eval_subst_valuation fun v : S => (onepoint_action s b a m).y v := by
    have h2 := convex_hull_monotone_indexed_norm_entropy_fiber_3 ![(!₂[0, s] : euclidean_plane), 0] (fun v : S => (onepoint_action s b a m).y v) fun j =>
      subset_convexHull ℝ _ (by
        fin_cases j
        · exact ⟨⟨.inl none, Finset.mem_insert_self _ _⟩, by simp [onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure]⟩
        · exact ⟨⟨.inr none, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, by simp
            [onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure]⟩)
    rwa [length_two_points, dist_comm, flat_instance_coproduct_construction.dist_zero_point_eq_t hs.le] at h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun μ _ => ?_)
    (flat_instance_indexed_norm_entropy_fiber.fiber_decomposition_ex_bound F _ S c hc (Finset.mem_insert_self (Sum.inl none) _) hs hV)
  congr 1
  exact matrix_reconstruction b a s m _ _ fun z => by
    have h2 := transport_of_construction b a s m z
    split_ifs with c1 c2 c2
    · exact h2.symm
    · exact absurd c1 c2
    · exact absurd c2 c1
    · exact zero_mul _

theorem ex_monotone_row_col_sum_filter (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 →
    e ≤ ρ k + γ i)
    (hG : 0 < G) : (onepoint_action s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (onepoint_action s
        b a m).ex F G := by
  let g : ∀ v, (onepoint_action s b a m).X v → ℕ := fun v => match v with
    | .inl none => fun k => ρ k
    | .inr none => fun i => γ i
    | _ => fun _ => 0
  have hg : ∀ x : (∀ v, (onepoint_action s b a m).X v), ∑ v, g v (x v) = ρ (x (.inl none)) + γ (x (.inr
      none)) := by
    intro x
    erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [g]
  have hD := flat_instance_coproduct_construction.restriction_to_degree_preserves_morphism (onepoint_action s b a m) g e fun x hx => by
    rw [hg]; rw [transport_of_construction] at hx; exact h _ _ (left_ne_zero_of_mul hx)
  have e' : onepoint_action s b a (fun k i => if ρ k + γ i = e then m k i else 0) =
      (onepoint_action s b a m).flat_set_T fun x => if ∑ v, g v (x v) = e then (onepoint_action s b a m).T x else 0 :=
    matrix_reconstruction b a s m _ _ fun z => by
      have h1 := hg z
      have h2 := transport_of_construction b a s m z
      simp only [h1]
      split_ifs
      exacts [h2.symm, zero_mul _]
  rw [e']; exact flat_instance_indexed_norm_entropy_fiber.divisibility_relation.dominates_ex_le F hD hG

omit [Fintype A] in
theorem weighted_family.shift_by_g (c : ℝ) (z) : (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up c).step_integral z = (block_diagonal_matrix_house_bound_infrastructure a).step_integral z + c := by
  classical
  simp only [weighted_family.step_integral]
  have h : ∀ l, (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up c).wt l (z l) = (block_diagonal_matrix_house_bound_infrastructure a).wt l (z l) + if l = none then c
      else 0 := by
    rintro (_ | _) <;> simp [weighted_family.block_diagonal_matrix_house_bound_infrastructure, weighted_family.up]
  have hc : (∑ l : (block_diagonal_matrix_house_bound_infrastructure fun i => (a i).up c).L, if l = none then c else 0) = c := by
    erw [Fintype.sum_option]; simpa using fun h => (h rfl).elim
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, hc]
  simp [weighted_family.block_diagonal_matrix_house_bound_infrastructure]
  rfl

theorem ex_shift_scales_by_exp (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (onepoint_action s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (onepoint_action s b a m).ex F G := by
  have ht : ∀ x, (((onepoint_action s b a m).up (c + c')).update_fields ((onepoint_action s b a m).up (c + c')).y
      (fun v x => (onepoint_action s (fun k => (b k).up c) (fun i => (a i).up c') m).wt v x)
      (onepoint_action s (fun k => (b k).up c) (fun i => (a i).up c') m).kronecker_delta_index).step_integral x =
        ((onepoint_action s b a m).up (c + c')).step_integral x := by
    intro x
    refine (product_construction_valuation_formula (fun k => (b k).up c) (fun i => (a i).up c') s m x).trans ?_
    refine Eq.trans ?_ (flat_instance_indexed_norm_entropy_fiber.valuation_of_shifted_locus (onepoint_action s b a m) (c + c') x).symm
    refine Eq.trans ?_ (congrArg (· + (c + c')) (product_construction_valuation_formula b a s m x).symm)
    erw [weighted_family.shift_by_g, weighted_family.shift_by_g]
    have key : ∀ P Q : ℝ, P + c + (Q + c') - s * Real.log (Fintype.card A) =
        P + Q - s * Real.log (Fintype.card A) + (c + c') := fun P Q => by ring
    exact key _ _
  exact (flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_weighted_shift F G _ _ _ ht).trans (flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift F _ _)

theorem ex_submatrix_equiv (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (onepoint_action s b a m).structure_dominance_transitive_closure (onepoint_action s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  classical
  have hl : link_exists_lift s (weighted_family.block_diagonal_matrix_house_bound_infrastructure b) (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) =
      link_exists_lift s ((weighted_family.block_diagonal_matrix_house_bound_infrastructure b).preimage_2 (Prod.map f id)) ((weighted_family.block_diagonal_matrix_house_bound_infrastructure a).preimage_2 (Prod.map e id))
        (fun β α => if β.2 = α.2 then m.submatrix f e β.1 α.1 else 0) := by
    symm; apply pair_reindex_invariant; intro g
    refine Fintype.sum_equiv (Equiv.prodCongr f (Equiv.refl A)) _ _ fun β => ?_
    exact Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl A)) _ _ fun α => rfl
  unfold onepoint_action; rw [hl]
  exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up (flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.g_S_bound (pair_loc_respects_loc (weighted_family.bundle_map_loc b f) (weighted_family.bundle_map_loc a e) _)) _

theorem ex_submatrix_eq (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (onepoint_action s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (onepoint_action s b a m).ex F G := by
  have h := ex_submatrix_equiv (b ∘ f) (a ∘ e) (s := s) (m.submatrix f e) e.symm f.symm
  simp [Function.comp_assoc, Matrix.submatrix_submatrix] at h
  exact flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G h (ex_submatrix_equiv b a m e f)

theorem ex_right_multiply_bound (a' : ι' → weighted_family A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').structure_dominance_transitive_closure (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG :
        0 < G) :
    (onepoint_action s b a' (m * q)).ex F G ≤
      (onepoint_action s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  simp only [onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (linear_combination_exponential_bound F s _ a a' q h
    (fun (β : κ × A) (α : ι × A) => if β.2 = α.2 then m β.1 α.1 else 0) hR ha hG)) (Real.exp_pos
        _).le
  congr 2; funext β α; split_ifs <;> simp [Matrix.mul_apply, *]

theorem ex_left_multiply_bound (b' : κ' → weighted_family A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').structure_dominance_transitive_closure (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG :
        0 < G) :
    (onepoint_action s b' a (p * m)).ex F G ≤
      (onepoint_action s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  classical
  simp only [onepoint_action, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, ex_pair_negation_symmetry F G s (weighted_family.block_diagonal_matrix_house_bound_infrastructure b'), ex_pair_negation_symmetry F G s (weighted_family.block_diagonal_matrix_house_bound_infrastructure b)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (linear_combination_exponential_bound F (-s) _ b b' (fun k k' => p k'
      k)
    (fun k k' hp => h k' k hp) (fun (α : ι × A) (β : κ × A) => if β.2 = α.2 then m β.1 α.1 else 0)
        hR hb hG))
    (Real.exp_pos _).le
  congr 2; funext α β; split_ifs <;> simp [Matrix.mul_apply, mul_comm, *]

open Classical in
private theorem ex_single_matrix_decomposition (k : κ) (i : ι) (c : ℚ) : onepoint_action s b a (Matrix.single k i c) =
    (link_exists_lift s ((weighted_family.block_diagonal_matrix_house_bound_infrastructure b).preimage_2 (Prod.mk k)) ((weighted_family.block_diagonal_matrix_house_bound_infrastructure a).preimage_2 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  unfold onepoint_action
  congr 1
  symm
  apply pair_reindex_invariant
  intro f
  simp only [Fintype.sum_prod_type, Matrix.single_apply, ite_mul, zero_mul, ite_and]
  rw [Fintype.sum_eq_single k fun x hx => by simp [Ne.symm hx]]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_eq_single i fun x hx => by simp [Ne.symm hx]]
  simp [Finset.sum_ite_eq]

open Classical in
theorem ex_single_le_canonical (k : κ) (i : ι) (c : ℚ) : (onepoint_action s b a (Matrix.single k i c)).structure_dominance_transitive_closure (shifted_pair
    s (b k) (a i)) := by
  rw [ex_single_matrix_decomposition]
  exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.trans (pair_scalar_kernel _ _ _ _ _)
    (flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.g_S_bound (pair_loc_respects_loc (weighted_family.bundle_fiber_loc b k) (weighted_family.bundle_fiber_loc a i) _))) _

open Classical in
theorem canonical_le_ex_single (k : κ) (i : ι) : (shifted_pair s (b k) (a i)).structure_dominance_transitive_closure (onepoint_action s b a (Matrix.single
    k i 1)) := by
  rw [ex_single_matrix_decomposition]
  simp only [one_mul]
  exact flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up (flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.g_S_bound (pair_loc_respects_loc (weighted_family.fiber_local_at_bundle_fiber b k) (weighted_family.fiber_local_at_bundle_fiber a i) _)) _

theorem ex_sum_decomposition_bound (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤
    R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (onepoint_action s b a m).ex F G ≤ ∑ k, ∑ i, (shifted_pair s (b k) (a i)).ex F G := by
  classical
  have hm : m = ∑ p : κ × ι, Matrix.single p.1 p.2 (m p.1 p.2) := by
    rw [Fintype.sum_prod_type]; exact Matrix.matrix_eq_sum_single m
  calc (onepoint_action s b a m).ex F G
      ≤ ∑ p : κ × ι, (onepoint_action s b a (Matrix.single p.1 p.2 (m p.1 p.2))).ex F G := by
        conv_lhs => rw [hm]
        exact ex_subadditivity F b a hs _ hR hb ha hG h0
    _ ≤ ∑ p : κ × ι, (shifted_pair s (b p.1) (a p.2)).ex F G :=
        Finset.sum_le_sum fun p _ => flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (ex_single_le_canonical b a p.1 p.2 _) h0
    _ = _ := Fintype.sum_prod_type _

theorem canonical_ex_shift_scales (t u : weighted_family A) (c c' : ℝ) :
    (shifted_pair s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (shifted_pair s t u).ex F G := by
  simp only [shifted_pair, pair_up_additive, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift]; ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
