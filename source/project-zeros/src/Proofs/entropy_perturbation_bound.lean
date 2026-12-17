module

public import Proofs.indexed_norm_entropy_shift

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open Flat (eval_subst_valuation)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem flat_instance_indexed_norm_entropy_fiber.entropy_bound_with_perturbation (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.tensor_X_extension v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.tensor_X_extension v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_zero_when_T_zero F G hT]
    exact mul_nonneg (a.ex_nonneg_flat_instance_energy_3 F G) (Real.exp_pos _).le
  classical
  have h := a.extend_exponential_upper_bound F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v boolean_component_weight => by rw [mem_singleton.1 hu, mem_singleton.1 boolean_component_weight])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.ex_nonneg_flat_instance_energy_3 F G))
  have h1 := approx_bound_indexed_norm_entropy_fiber (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, boolean_component_weight⟩ | p)
      · simp [mem_singleton.1 boolean_component_weight, hR]
      · simpa [dist_comm] using hq p)
  rw [constant_zero_indexed_norm_entropy_fiber] at h1
  have := nonneg_indexed_norm_entropy_fiber_4 fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  gcongr
  linarith

def weighted_family.approximation_step_frobenius_approximation_convergence (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → euclidean_plane) : weighted_family C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  mul_fintype := Sum.rec e.mul_fintype fun _ => inferInstance
  T γ z := Z_F_family (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  kronecker_delta_index := e.kronecker_delta_index

omit [Fintype A] [Fintype C] in
theorem weighted_family.of_indexed_norm_entropy_fiber_2 (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → euclidean_plane) (z) :
    (e.approximation_step_frobenius_approximation_convergence π c q).step_integral z = e.step_integral fun l => z (.inl l) := by
  simp only [weighted_family.step_integral]
  erw [Fintype.sum_sum_type]
  simp [weighted_family.approximation_step_frobenius_approximation_convergence]

theorem flat_instance_indexed_norm_entropy_fiber.extend_of (a : flat_instance_indexed_norm_entropy_fiber) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → euclidean_plane) (z) :
    (a.tensor_X_extension v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  simp only [flat_instance_indexed_norm_entropy_fiber.step_integral]
  erw [Fintype.sum_sum_type]
  simp [flat_instance_indexed_norm_entropy_fiber.tensor_X_extension]

omit [Fintype A] in
private theorem identity_indexed_norm_entropy_fiber (s : ℝ) (t : weighted_family B) (e : weighted_family A) (π : C → A) (c : C → M)
    (q : Q → euclidean_plane) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (link_exists_lift s t (e.approximation_step_frobenius_approximation_convergence π c q) k).structure_dominance_transitive_closure ((link_exists_lift s t (e.approximation_step_frobenius_approximation_convergence π c fun _ : Unit => 0) k).tensor_X_extension (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [link_exists_lift, weighted_family.approximation_step_frobenius_approximation_convergence, flat_instance_indexed_norm_entropy_fiber.tensor_X_extension, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (indicator_mul_rational (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, Z_F_family (∀ p, z (.inr (.inr p)) = c α) =
        Z_F_family (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          Z_F_family (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← indicator_conjunction_multiplicative]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [link_exists_lift, weighted_family.approximation_step_frobenius_approximation_convergence, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [flat_instance_indexed_norm_entropy_fiber.extend_of, bifunctor_section_eval, bifunctor_section_eval, weighted_family.of_indexed_norm_entropy_fiber_2, weighted_family.of_indexed_norm_entropy_fiber_2]
    exact le_rfl

omit [Fintype A] in
theorem entropy_perturbation_bound (s : ℝ) (t : weighted_family B) (e : weighted_family A) (π : C → A) (c : C → M) (q : Q → euclidean_plane) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (link_exists_lift s t (e.approximation_step_frobenius_approximation_convergence π c q) k).ex F G ≤
      (link_exists_lift s t (e.approximation_step_frobenius_approximation_convergence π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((identity_indexed_norm_entropy_fiber s t e π c q h₀ k).dominates_ex_le F hG).trans
    (flat_instance_indexed_norm_entropy_fiber.entropy_bound_with_perturbation F _ _ _ q hR (fun p => by simpa [link_exists_lift, weighted_family.approximation_step_frobenius_approximation_convergence] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem weighted_family.reindexed_sequence_loc_bound (a : ι → weighted_family A) (f : P → ι) :
    (block_diagonal_matrix_house_bound_infrastructure fun p => a (f p)).Loc ((block_diagonal_matrix_house_bound_infrastructure a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst (block_diagonal_matrix_house_bound_infrastructure a).d) := by
  let φ (x' : ∀ l, ((block_diagonal_matrix_house_bound_infrastructure a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst (block_diagonal_matrix_house_bound_infrastructure a).d).X l) :
      ∀ o, (block_diagonal_matrix_house_bound_infrastructure fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (block_diagonal_matrix_house_bound_infrastructure fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (pair_shift a (f p) y) fun _ => p) = pair_shift _ p y := by
    refine (section_characterization (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (update_at_index_gives_value y l)
  refine Loc.loc_criterion_via_finite_decomposition (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (pair_shift a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => Z_F_family (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change Z_F_family _ * (block_diagonal_matrix_house_bound_infrastructure a).T (f ω.1, ω.2) _ = _
    erw [fiber_sum_decomposition_tensor_product_filtration, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← indicator_conjunction_multiplicative]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine kernel_contains_indicator_of_intersection (fun j => (block_diagonal_matrix_house_bound_infrastructure fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [fiber_sum_decomposition_tensor_product_filtration]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [indicator_nonzero_iff, hφ] at hK
    subst hK
    erw [section_projection_matches_fiber, of_indexed_norm_entropy_fiber_2]
    exact (section_projection_matches_fiber (a := a) y).ge

omit [Fintype B] in
theorem weighted_family.reindexed_sequence_loc_bound_with_coefficients (a : ι → weighted_family A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((block_diagonal_matrix_house_bound_infrastructure a).approximation_step_frobenius_approximation_convergence (Prod.map f id) Prod.fst fun _ : Unit => 0).integral_step_def
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((block_diagonal_matrix_house_bound_infrastructure a).integral_step_def k) := by
  classical
  refine Loc.loc_criterion_via_map_and_valuation (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * Z_F_family (x (.inl none) = f (x (.inr ()))))
    (kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (of_indexed_norm_entropy_fiber_2 (block_diagonal_matrix_house_bound_infrastructure a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (Z_F_family (∀ u : Unit, x (.inr u) = α.1) *
      (block_diagonal_matrix_house_bound_infrastructure a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * Z_F_family (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (block_diagonal_matrix_house_bound_infrastructure a).T ω fun l => x (.inl l)
  erw [bundle_T_sum_reduction, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [indicator_false_eq_zero_indexed_norm_entropy_fiber fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [indicator_true_eq_one_indexed_norm_entropy_fiber h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [indicator_true_eq_one_indexed_norm_entropy_fiber fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [indicator_false_eq_zero_indexed_norm_entropy_fiber h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, bundle_T_vanishes_off_diagonal (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem reindexed_sequence_exponential_bound (s : ℝ) (t : weighted_family B) (a : ι → weighted_family A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (link_exists_lift s t (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (link_exists_lift s t (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(weighted_family.block_diagonal_matrix_house_bound_infrastructure a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [weighted_family.block_diagonal_matrix_house_bound_infrastructure] using hR
    · exact ha i l
  refine ((pair_loc_via t ((weighted_family.reindexed_sequence_loc_bound a f).integral_step_def _)).g_S_bound.dominates_ex_le F hG).trans ?_
  refine (entropy_perturbation_bound F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (pair_loc_via t (weighted_family.reindexed_sequence_loc_bound_with_coefficients a f c k)).g_S_bound.dominates_ex_le F hG

theorem linear_combination_exponential_bound (s : ℝ) (t : weighted_family B) (a : ι → weighted_family A) (a' : ι' → weighted_family A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').structure_dominance_transitive_closure (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (link_exists_lift s t (weighted_family.block_diagonal_matrix_house_bound_infrastructure a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (link_exists_lift s t (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := pair_reindex_invariant s t (weighted_family.block_diagonal_matrix_house_bound_infrastructure a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have nonvanishing_log_representation : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (pair_loc_via _ ((weighted_family.bundle_map_loc a' fun p : P => p.1.2).integral_step_def _)).g_S_bound.dominates_ex_le F hG
    _ ≤ _ := (pair_respects .refl (weighted_family.map_preserves_tensor_product_filtration fun p : P => h _ _ p.2) _).dominates_ex_le F hG
    _ ≤ _ := reindexed_sequence_exponential_bound F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left nonvanishing_log_representation (mul_nonneg Real.pi_pos.le hR)) hG.le)) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F G _)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
