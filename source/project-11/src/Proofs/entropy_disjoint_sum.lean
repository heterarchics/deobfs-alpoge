module

public import Proofs.sigma_fiber_construction
public import Proofs.flat_valuation_support
import Proofs.entropy_coefficient_consistency

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber slice_fiber_entropy_decomposition
open Flat (eval_subst_valuation)

theorem entropy_inequality_with_log_card {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → euclidean_plane) (q : V) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio T wt + ((eval_subst_valuation fun v : (insert q S : Finset V) => y v) - eval_subst_valuation fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio (conditional_rational_weight_indexed_norm_entropy_fiber {u} q c T) fun v a => wt v a.1 := by
  have house_one_le_one_house_function_and_theta_polynomials {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v boolean_component_weight v' hv'
    rw [mem_singleton.1 boolean_component_weight, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine valuation_structure_indexed_norm_entropy_fiber.entropy_bound_from_multiset_sup _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : approximation_data_structure_inner_product_convergence (color_indicator (fun _ a => a) T n τ) (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) := by
    refine support_preserving_map_relation (fun v a => exact_fiber_cardinality a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (nonzero_implies_fiber_and_nonzero hz).1
    rw [fiber_count_function_evaluation, ite_eq_left hz, step_indicator_diff_orthogonal_pair_lattice_steps, ite_eq_left fun v => (hz v).supported_on_finset_sum_eq (wt v)]
  have h_k_g_snd := hres.ne_zero_of_equiv hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := flat_val_inequality_with_log_card F ρ' (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) h_k_g_snd (fun g x => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, power_2, ρ', hT, hw]) S
    (fun v boolean_component_weight x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).entropy_bound_via_multiset_construction ((coefficient_consistency_implies_property (singleton_nonempty u) (house_one_le_one_house_function_and_theta_polynomials T c) q).ne_zero_of_equiv h0)
      (fun v a => wt v a.1)
      ((coefficient_consistency_implies_property (c := c') (singleton_nonempty u) (house_one_le_one_house_function_and_theta_polynomials _ c') q).ne_zero_of_equiv h_k_g_snd)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [multi_index_commutation]
        simp only [conditional_rational_weight_indexed_norm_entropy_fiber, step_indicator_diff_orthogonal_pair_lattice_steps, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.project_x hres y
    have h4 : weighted_type_sum wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [entropy_val_simp] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' boolean_component_weight]
      · rw [Function.update_of_ne h]
    have h_submodule_pow_le (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v boolean_component_weight (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [step_indicator_diff_orthogonal_pair_lattice_steps, power_2, hwt, h_submodule_pow_le]

variable (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → euclidean_plane)

open Classical in
def constrained_T_function (D : Finset Q) (z : ∀ v, (a.flat_glue_vertex v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disj_sum_index_set (S : Finset a.V) (D : Finset Q) : Finset (a.flat_glue_vertex v₀ c q).V := S.disjSum D

theorem extend_eval (z : ∀ v, (a.flat_glue_vertex v₀ c q).X v) : (a.flat_glue_vertex v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  have : (a.flat_glue_vertex v₀ c q).step_integral z = ∑ v : a.V ⊕ Q, (a.flat_glue_vertex v₀ c q).wt v (z v) + a.kronecker_delta_index := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.kronecker_delta_index) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem constrained_T_univ_equals_T : constrained_T_function a v₀ c q univ = (a.flat_glue_vertex v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem constrained_T_insert_recursion (D : Finset Q) (p : Q) (z : ∀ v, (a.flat_glue_vertex v₀ c q).X v) : constrained_T_function a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then constrained_T_function a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem disj_sum_insert_right (S : Finset a.V) (D : Finset Q) (p : Q) :
    disj_sum_index_set a v₀ c q S (insert p D) = insert (.inr p) (disj_sum_index_set a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem weight_empty_D_equals_S (S : Finset a.V) :
    (eval_subst_valuation fun v : disj_sum_index_set a v₀ c q S ∅ => (a.flat_glue_vertex v₀ c q).y v) = eval_subst_valuation fun v : S => a.y v := by
  refine length_range_invariant _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, boolean_component_weight⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 boolean_component_weight⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 boolean_component_weight) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem card_sum_elim_eq_card_sum_over_subset (S : Finset a.V) :
    (eval_subst_valuation fun v : disj_sum_index_set a v₀ c q S univ => (a.flat_glue_vertex v₀ c q).y v) = eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) := by
  refine length_range_invariant _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, boolean_component_weight⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 boolean_component_weight⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem of_construction_flat_instance_fiber_sigma (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.field_lifting_and_implicit_function ((a.flat_glue_vertex v₀ c q).flat_set_T (constrained_T_function a v₀ c q D)) := by
  classical
  refine field_lifting_and_implicit_function.criterion ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (extend_eval a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem nonzero_flat_instance_fiber_sigma (h0 : a.T ≠ 0) (D : Finset Q) : constrained_T_function a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  field_lifting_and_implicit_function.ne_zero_of_equiv (of_construction_flat_instance_fiber_sigma a v₀ c q D fun _ _ => c (x v₀)) h0

theorem construction_flat_instance_fiber_sigma : a.field_lifting_and_implicit_function (a.flat_glue_vertex v₀ c q) := by
  have := of_construction_flat_instance_fiber_sigma a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [constrained_T_univ_equals_T] at this

theorem empty_selection : ((a.flat_glue_vertex v₀ c q).flat_set_T (constrained_T_function a v₀ c q ∅)).field_lifting_and_implicit_function a :=
  field_lifting_and_implicit_function.via_predicate_support (a := (a.flat_glue_vertex v₀ c q).flat_set_T (constrained_T_function a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (extend_eval a v₀ c q z).le

def energy_of_selection (D : Finset Q) : ℝ := ((a.flat_glue_vertex v₀ c q).flat_set_T (constrained_T_function a v₀ c q D)).flat_energy F

theorem energy_empty_eq_base (h0 : a.T ≠ 0) : energy_of_selection F a v₀ c q ∅ = a.flat_energy F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (field_lifting_and_implicit_function.counting_at_N_bound F (empty_selection a v₀ c q) (nonzero_flat_instance_fiber_sigma a v₀ c q h0 ∅))
    (field_lifting_and_implicit_function.counting_at_N_bound F (of_construction_flat_instance_fiber_sigma a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem energy_univ_eq_construction : energy_of_selection F a v₀ c q univ = (a.flat_glue_vertex v₀ c q).flat_energy F := by
  rw [energy_of_selection, constrained_T_univ_equals_T]
  rfl

variable (c : ∀ v, a.X v → M)

def x_implies_M : ∀ v, (a.flat_glue_vertex v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem energy_insert_bound (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : energy_of_selection F a v₀ (c v₀) q (insert p D) ≤ energy_of_selection F a v₀ (c v₀) q D +
      ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q S (insert p D) => (a.flat_glue_vertex v₀ (c v₀) q).y v) -
        eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q S D => (a.flat_glue_vertex v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ disj_sum_index_set a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have almost_every (z) (hz : constrained_T_function a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ disj_sum_index_set a v₀ (c v₀) q S D, x_implies_M a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := entropy_coloring_bound F.tovaluation_class_entropy_decomposition_determinant_2 (nonzero_flat_instance_fiber_sigma a v₀ (c v₀) q h0 D) (a.flat_glue_vertex v₀ (c v₀) q).y (a.flat_glue_vertex v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (x_implies_M a v₀ q c) (fun z hz u hu v boolean_component_weight => (almost_every z hz u hu).trans (almost_every z hz v boolean_component_weight).symm) (.inr p)
  have h2 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (a.flat_glue_vertex v₀ (c v₀) q).y).entropy_transfer_via_map
    (T := conditional_rational_weight_indexed_norm_entropy_fiber (disj_sum_index_set a v₀ (c v₀) q S D) (.inr p) (x_implies_M a v₀ q c) (constrained_T_function a v₀ (c v₀) q D))
    (fun v x => (x, x_implies_M a v₀ q c v x)) (fun z => ?_) (nonzero_flat_instance_fiber_sigma a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.flat_glue_vertex v₀ (c v₀) q).wt) (wt := fun v x => (a.flat_glue_vertex v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [f_g_eq, f_g_eq, ← disj_sum_insert_right] at h1
    exact (add_le_add_left (h2.trans h1) a.kronecker_delta_index).trans_eq (add_right_comm ..)
  · rw [constrained_T_insert_recursion]
    by_cases hz : constrained_T_function a v₀ (c v₀) q D z = 0
    · simp only [conditional_rational_weight_indexed_norm_entropy_fiber, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (almost_every z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem energy_univ_upper_bound (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.flat_glue_vertex v₀ (c v₀) q).flat_energy F ≤ a.flat_energy F +
      (eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) - eval_subst_valuation fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : energy_of_selection F a v₀ (c v₀) q D ≤ a.flat_energy F +
      ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q S D => (a.flat_glue_vertex v₀ (c v₀) q).y v) - eval_subst_valuation fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [energy_empty_eq_base F a v₀ _ q h0, weight_empty_D_equals_S, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [energy_insert_bound F a v₀ q c h0 S hc h₀ D p]
  simpa only [energy_univ_eq_construction, card_sum_elim_eq_card_sum_over_subset] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem energy_insert_lower_bound (D : Finset Q) {p : Q} (hp : p ∉ D) : energy_of_selection F a v₀ (c v₀) q D +
    ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q univ (insert p D) => (a.flat_glue_vertex v₀ (c v₀) q).y v) -
      eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q univ D => (a.flat_glue_vertex v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    energy_of_selection F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ disj_sum_index_set a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) boolean_component_weight
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) boolean_component_weight
    · exact ⟨v, fun h => boolean_component_weight (inr_mem_disjSum.2 h), rfl⟩
  have hD := nonzero_flat_instance_fiber_sigma a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.flat_glue_vertex v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := entropy_inequality_with_log_card F ρ' hD (fun g z => ?_) (wt := (a.flat_glue_vertex v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (disj_sum_index_set a v₀ (c v₀) q univ D) (fun v boolean_component_weight z m => ?_) (fun v boolean_component_weight m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (x_implies_M a v₀ q c) hc (a.flat_glue_vertex v₀ (c v₀) q).y (.inr p)
  · have h2 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 (a.flat_glue_vertex v₀ (c v₀) q).y).entropy_transfer_via_map (X := fun v => (a.flat_glue_vertex v₀ (c v₀) q).X v × M)
      (S := conditional_rational_weight_indexed_norm_entropy_fiber {.inl v₀} (.inr p) (x_implies_M a v₀ q c) (constrained_T_function a v₀ (c v₀) q D))
      (T := constrained_T_function a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((coefficient_consistency_implies_property (singleton_nonempty _) (fun x _ v boolean_component_weight v' hv' => by
        rw [mem_singleton.1 boolean_component_weight, mem_singleton.1 hv']) _).ne_zero_of_equiv hD)
      (ws := fun v x => (a.flat_glue_vertex v₀ (c v₀) q).wt v x.1) (wt := (a.flat_glue_vertex v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← disj_sum_insert_right] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.kronecker_delta_index)
    · rw [constrained_T_insert_recursion]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v boolean_component_weight
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v boolean_component_weight
    rfl

theorem base_energy_lower_bound : a.flat_energy F + (eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) ≤
    (a.flat_glue_vertex v₀ (c v₀) q).flat_energy F := by
  have e₀ : (eval_subst_valuation fun v : (univ : Finset a.V) => a.y v) = eval_subst_valuation a.y :=
    length_range_invariant _ _ (by ext; simp)
  have e₁ : eval_subst_valuation (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = eval_subst_valuation (Sum.elim a.y q) :=
    length_range_invariant _ _ (by ext; simp)
  have key (D : Finset Q) : a.flat_energy F +
      ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q univ D => (a.flat_glue_vertex v₀ (c v₀) q).y v) - eval_subst_valuation a.y) *
        Real.log (Fintype.card M) ≤ energy_of_selection F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [energy_empty_eq_base F a v₀ _ q h0, weight_empty_D_equals_S, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [energy_insert_lower_bound F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [energy_univ_eq_construction, card_sum_elim_eq_card_sum_over_subset, e₁] using key univ
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
