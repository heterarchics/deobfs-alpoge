module

public import Proofs.tensor_product_pairing_ex

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B ι : Type} [Fintype ι] {c : ι → weighted_family A} {e : weighted_family (ι × A)}

theorem locality_from_component_data (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, Z_F_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, e.step_integral (n i y) ≤ (c i).step_integral y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (interleaved_element_construction : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, interleaved_element_construction l i = interleaved_element_construction l j)
    (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = interleaved_element_construction l i) :
    e.Loc (block_diagonal_matrix_house_bound_infrastructure c) := by
  refine Loc.Loc_of_bundle_data n hT hw (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = interleaved_element_construction l (x' none))
    (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun i y x => ⟨fun H => funext fun l => ?_, ?_⟩
  · rcases j with q | l
    · simp only [Sum.elim_inl, h (g q) rfl, h' (some q) (hd q).symm]
    · have eq (q) (hq : g q = l) := h' (some q) ((hd q).symm.trans (congrArg e.d hq))
      have matrix_dim := (hbl l).elim (fun h0 => congrArg (interleaved_element_construction l) (h' none h0.symm)) fun hc => hc _ _
      simp only [Sum.elim_inr, h l rfl, matrix_dim]
      exact propext (imp_congr (forall₂_congr fun q hq => by rw [eq q hq]) Iff.rfl)
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (H (.inl ⟨i, l'⟩) (y l') (update_at_index_gives_value y l')).trans (hr i y l').symm
    · push_neg at hl
      exact (H (.inr l) fun ⟨j, l'⟩ hq =>
        update_off_index_is_none y (fun hj => by subst hj; exact hl l' hq) l').trans (hn i y l hl).symm
  · rintro rfl (⟨j, l⟩ | l)
    · intro v boolean_component_weight
      by_cases hj : j = i
      · subst hj
        obtain rfl := Option.some.inj ((update_at_index_gives_value y l).symm.trans boolean_component_weight)
        exact hr _ y l
      · simp [update_off_index_is_none y hj l] at boolean_component_weight
    · exact fun H => hn i y l fun l' hl' =>
        Option.some_ne_none _ ((update_at_index_gives_value y l').symm.trans (H _ hl'))

theorem locality_via_retraction (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, Z_F_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).step_integral y ≤ e.step_integral (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (block_diagonal_matrix_house_bound_infrastructure c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (block_diagonal_matrix_house_bound_infrastructure c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = pair_shift c i y) : (block_diagonal_matrix_house_bound_infrastructure c).Loc e := by
  refine Loc.loc_criterion_via_finite_decomposition (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (kernel_contains_indicator_of_intersection (block_diagonal_matrix_house_bound_infrastructure c).d (fun o x x' => x o = φ x' o) (fun o x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hn, fiber_sum_decomposition_tensor_product_filtration]) fun ω x y _ h => ?_
  · simp only [h o rfl, hφ o x₁' x₂' h']
  · obtain rfl := (indicator_nonzero_iff.1 h).trans (hn _ _)
    exact (section_projection_matches_fiber y).trans_le (hw _ y)

theorem locality_via_section (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, Z_F_family (x = n ω.1 y) * (c ω.1).T ω.2 y)
    (hw : ∀ i y, (c i).step_integral y ≤ e.step_integral (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2)
    (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (block_diagonal_matrix_house_bound_infrastructure c).Loc (e.approximation_step_frobenius_approximation_convergence id Prod.fst e.d) := by
  classical
  let m (i) (y : ∀ l, (c i).X l) : ∀ l, (e.approximation_step_frobenius_approximation_convergence id Prod.fst e.d).X l := Sum.rec (n i y) fun _ => i
  refine locality_via_retraction m (fun ω x => ?_)
    (fun i y => (hw i y).trans_eq (of_indexed_norm_entropy_fiber_2 _ _ _ _ (m i y)).symm)
    (fun x => Option.rec (x (.inr l₀)) fun q =>
      if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    (fun o x x' h => ?_) fun i y => (section_characterization _).2
      ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans
      (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((indicator_conjunction_multiplicative _ _).symm.trans
      (congrArg Z_F_family (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rcases o with _ | q
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none)
        (h (.inr (g q)) (hd q)) (h (.inl (g q)) (hd q))

theorem locality_via_index_function (idx : (∀ l, e.X l) → ι)
    (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.approximation_step_frobenius_approximation_convergence id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.loc_criterion_via_map_and_valuation (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => Z_F_family (x (.inr ()) = idx fun l => x (.inl l)))
    (kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := 0) fun x₁ x₂ _ _ h _ => by
      simp only [h (.inr ()) rfl, hi _ _ fun l => h (.inl l)])
    (fun ω x => ?_) fun _ x _ => (of_indexed_norm_entropy_fiber_2 _ _ _ _ x).le
  show _ * e.T ω _ = _
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · rw [h0, mul_zero, mul_zero]
  · exact congrArg (· * _) (congrArg Z_F_family (propext
      ⟨fun H => (H ()).trans (h ω _ h0).symm, fun H _ => H.trans (h ω _ h0)⟩))

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → weighted_family A) (a' : ι' → weighted_family B)

def pair_product_construction : weighted_family ((ι × ι') × A × B) :=
  ((block_diagonal_matrix_house_bound_infrastructure a).mul (block_diagonal_matrix_house_bound_infrastructure a')).preimage_2 fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def mul_X_def (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) :
    ∀ l, (pair_product_construction a a').X l :=
  Sum.rec (pair_shift a p.1 fun l => y (.inl l)) (pair_shift a' p.2 fun l => y (.inr l))

private def pair_product_L_inclusion : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (pair_product_construction a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem mul_transition_formula (ω x) : (pair_product_construction a a').T ω x =
    ∑ y, Z_F_family (x = mul_X_def a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (fiber_sum_decomposition_tensor_product_filtration ..) (fiber_sum_decomposition_tensor_product_filtration ..)).trans
    ((sum_split_sum_type_circuit_complexity_encoding_2 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans
      (sum_congr rfl fun y _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)))
  refine (indicator_conjunction_multiplicative _ _).symm.trans (congrArg Z_F_family (propext
    ⟨fun h => funext (Sum.rec (congrFun h.1) (congrFun h.2)), ?_⟩))
  rintro rfl
  exact ⟨rfl, rfl⟩

private theorem pairwise_mul_eq (p y) :
    (pair_product_construction a a').step_integral (mul_X_def a a' p y) = ((a p.1).mul (a' p.2)).step_integral y :=
  (weighted_family.mul_eval_add (block_diagonal_matrix_house_bound_infrastructure a) (block_diagonal_matrix_house_bound_infrastructure a') _).trans ((congrArg₂ (· + ·) (section_projection_matches_fiber _) (section_projection_matches_fiber _)).trans
    (weighted_family.mul_eval_add _ _ y).symm)

private theorem pairwise_d_eq (q) :
    (pair_product_construction a a').d (pair_product_L_inclusion a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem pairwise_mul_is_loc : (pair_product_construction a a').Loc (block_diagonal_matrix_house_bound_infrastructure fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine locality_from_component_data (mul_X_def a a') (mul_transition_formula a a') (fun p y => (pairwise_mul_eq a a' p y).le)
    (pair_product_L_inclusion a a') (pairwise_d_eq a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => some v | ⟨_, .inr _⟩, v => some v)
    (fun i y l => by rcases l with l | l <;> exact update_at_index_gives_value _ l)
    (fun l i => match l with
      | .inl none => i.1 | .inr none => i.2 | .inl (some _) => none | .inr (some _) => none)
    (fun l => match l with
      | .inl none | .inr none => .inl rfl
      | .inl (some _) | .inr (some _) => .inr fun _ _ => rfl) fun i y l h => ?_
  rcases l with (_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)
  exacts [rfl, update_off_index_is_none _ (fun hj => by subst hj; exact h (.inl l) rfl) l, rfl,
    update_off_index_is_none _ (fun hj => by subst hj; exact h (.inr l) rfl) l]

theorem pairwise_mul_loc_composition : (block_diagonal_matrix_house_bound_infrastructure fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((pair_product_construction a a').approximation_step_frobenius_approximation_convergence id Prod.fst (pair_product_construction a a').d) := by
  refine locality_via_section (mul_X_def a a') (mul_transition_formula a a') (fun p y => (pairwise_mul_eq a a' p y).ge)
    (pair_product_L_inclusion a a') (pairwise_d_eq a a')
    (fun q v => match q, v with | ⟨_, .inl _⟩, v => v | ⟨_, .inr _⟩, v => v)
    (fun i y l => by rcases l with l | l <;> exact update_at_index_gives_value _ l) (l₀ := .inl none) rfl

theorem constant_zero_loc :
    ((pair_product_construction a a').approximation_step_frobenius_approximation_convergence id Prod.fst fun _ : Unit => 0).Loc (pair_product_construction a a') :=
  locality_via_index_function (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ hx => Prod.ext
      (congrFun (bundle_T_nonzero_surjective (left_ne_zero_of_mul hx)).choose_spec none)
      (congrFun (bundle_T_nonzero_surjective (right_ne_zero_of_mul hx)).choose_spec none)
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → weighted_family A)

def pi_product_construction (P : Type) [Fintype P] : weighted_family ((P → ι) × (P → A)) :=
  (weighted_family.iInf_mem_x fun _ : P => block_diagonal_matrix_house_bound_infrastructure a).preimage_2 fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def pi_product_X_embedding (f : P → ι) (y : ∀ l, (weighted_family.iInf_mem_x fun p => a (f p)).X l) : ∀ l, (pi_product_construction a P).X l :=
  fun l => pair_shift a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem T_expand_sum (ω : (P → ι) × (P → A)) (x) : (pi_product_construction a P).T ω x =
    ∑ y, Z_F_family (x = pi_product_X_embedding a ω.1 y) * (weighted_family.iInf_mem_x fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => fiber_sum_decomposition_tensor_product_filtration a _ _).trans ((Fintype.prod_sum _).trans
    (Fintype.sum_equiv (Equiv.piCurry _).symm _ _ fun Y => ?_))
  refine prod_mul_distrib.trans (congrArg (· * _) ((indicator_universal_product _).symm.trans (congrArg Z_F_family
    (propext ⟨fun H => funext fun l => congrFun (H l.1) l.2, ?_⟩))))
  rintro rfl p
  rfl

omit [DecidableEq P] in
private theorem of_T_construction (f : P → ι) (y) :
    (pi_product_construction a P).step_integral (pi_product_X_embedding a f y) = (weighted_family.iInf_mem_x fun p => a (f p)).step_integral y :=
  (weighted_family.sigma_type_weight_decomposition (fun _ : P => block_diagonal_matrix_house_bound_infrastructure a) (pi_product_X_embedding a f y)).trans
    ((sum_congr rfl fun p _ => section_projection_matches_fiber fun l => y ⟨p, l⟩).trans (weighted_family.sigma_type_weight_decomposition _ y).symm)

theorem T_construction_is_loc : (pi_product_construction a P).Loc (block_diagonal_matrix_house_bound_infrastructure fun f : P → ι => weighted_family.iInf_mem_x fun p => a (f p)) := by
  refine locality_from_component_data (pi_product_X_embedding a) (T_expand_sum a) (fun f y => (of_T_construction a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ v => some v)
    (fun _ _ l => update_at_index_gives_value _ l.2)
    (fun l f => match l with | ⟨p, none⟩ => f p | ⟨_, some _⟩ => none)
    (fun l => match l with | ⟨_, none⟩ => .inl rfl | ⟨_, some _⟩ => .inr fun _ _ => rfl)
    fun f y l h => ?_
  rcases l with ⟨p, _ | ⟨j, l⟩⟩
  exacts [rfl, update_off_index_is_none _ (fun (hj : j = f p) => by subst hj; exact h ⟨p, l⟩ rfl) l]
end pi

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
