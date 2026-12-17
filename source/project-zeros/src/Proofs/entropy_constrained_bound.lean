module

public import Proofs.flat_instance_sigma_decomposition
public import Proofs.flat_function_support
import Proofs.slice_fiber_entropy_bound

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber slice_fiber_entropy_decomposition
open Flat (eval_subst_valuation)

theorem entropy_increment_bound {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → euclidean_plane)
    (q : V) : (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio T wt + ((eval_subst_valuation fun v : (insert q S : Finset V) => y v) -
      eval_subst_valuation fun v : S => y v) * Real.log (Fintype.card I) ≤
      (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).sup_valuation_ratio (conditional_labeling_weight {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).phi_upper_bound_from_pointwise h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have h_transpose_commute : approximation_data_structure_inner_product_convergence (color_indicator (fun _ a => a) T n τ) (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) :=
    multilinear_map_equivalence (fun v a => exact_fiber_type a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).sum_over_enumeration (wt v)
      simp [weighted_count_conditional, step_indicator_diff_orthogonal_pair_lattice_steps, hx, hs])
      fun x hx => (nonzero_count_implies_fibers_and_nonzero_terms hx).1
  have valuation_compat_3 := h_transpose_commute.equiv_nonzero_T hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, step_indicator_diff_orthogonal_pair_lattice_steps T wt n b (Function.update x v a) =
      step_indicator_diff_orthogonal_pair_lattice_steps T wt n b x := by
    intro v boolean_component_weight x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ boolean_component_weight]
      · rw [Function.update_of_ne h]
    have hp : power_2 n T (Function.update x v a) = power_2 n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v boolean_component_weight]
    simp only [step_indicator_diff_orthogonal_pair_lattice_steps, hs, hp]
  have h2 := flat_function_value_inequality F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) valuation_compat_3 (fun g x => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, power_2, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, conditional_labeling_weight {u} q (fun v a i => c v (a i)) (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun boolean_component_weight => hz (by
        simp only [conditional_labeling_weight, step_indicator_diff_orthogonal_pair_lattice_steps]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) boolean_component_weight)
  have h3 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 y).multi_arg_phi_bound
    ((of_slice_fiber_entropy_decomposition (c := c) (singleton_nonempty u) (by simp) q).equiv_nonzero_T h0) (fun v a => wt v a.1)
    ((of_slice_fiber_entropy_decomposition (singleton_nonempty u) (by simp) q).equiv_nonzero_T valuation_compat_3)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [commutes_with_slice_fiber_entropy_decomposition]; simp [conditional_labeling_weight, step_indicator_diff_orthogonal_pair_lattice_steps, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.tovaluation_class_entropy_decomposition_determinant_3.lift_to_power h_transpose_commute y
  simp only [entropy_val_simp] at h3 ⊢
  have h4 : weighted_sum_indexed_norm_entropy_fiber wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : flat_instance_indexed_norm_entropy_fiber) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → euclidean_plane)

open Classical in
def constrained_T_function (D : Finset Q) (z : ∀ v, (a.tensor_X_extension v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disj_sum_index_set (S : Finset a.V) (D : Finset Q) : Finset (a.tensor_X_extension v₀ c q).V := S.disjSum D

private theorem nonzero_implies_consistency_on_D {D : Finset Q} {z : ∀ v, (a.tensor_X_extension v₀ c q).X v}
    (h : constrained_T_function a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [constrained_T_function, if_neg fun h' => hn (h' p hp)])

theorem extend_of (z : ∀ v, (a.tensor_X_extension v₀ c q).X v) :
    (a.tensor_X_extension v₀ c q).step_integral z = a.step_integral fun v => z (.inl v) := by
  unfold flat_instance_indexed_norm_entropy_fiber.step_integral
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [flat_instance_indexed_norm_entropy_fiber.tensor_X_extension])

theorem full_set_count_equals_T : constrained_T_function a v₀ c q univ = (a.tensor_X_extension v₀ c q).T := by
  funext z; simp only [constrained_T_function, flat_instance_indexed_norm_entropy_fiber.tensor_X_extension]; congr 1; simp

open Classical in
theorem insert_step_count_recursion (D : Finset Q) (p : Q) (z : ∀ v, (a.tensor_X_extension v₀ c q).X v) :
    constrained_T_function a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then constrained_T_function a v₀ c q D z else 0 := by
  simp [constrained_T_function, ite_and]

theorem support_insert_decomposition (S : Finset a.V) (D : Finset Q) (p : Q) :
    disj_sum_index_set a v₀ c q S (insert p D) = insert (.inr p) (disj_sum_index_set a v₀ c q S D) := by
  unfold disj_sum_index_set flat_instance_indexed_norm_entropy_fiber.tensor_X_extension
  ext (v | v) <;> simp

theorem empty_support_cardinality_identity (S : Finset a.V) :
    (eval_subst_valuation fun v : disj_sum_index_set a v₀ c q S ∅ => (a.tensor_X_extension v₀ c q).y v) = eval_subst_valuation fun v : S => a.y v :=
  range_eq_2 _ _ (by ext; unfold disj_sum_index_set flat_instance_indexed_norm_entropy_fiber.tensor_X_extension; simp [Sum.exists])

theorem full_support_cardinality_decomposition (S : Finset a.V) :
    (eval_subst_valuation fun v : disj_sum_index_set a v₀ c q S univ => (a.tensor_X_extension v₀ c q).y v) =
      eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) :=
  range_eq_2 _ _ (by ext; unfold disj_sum_index_set flat_instance_indexed_norm_entropy_fiber.tensor_X_extension; simp [Sum.exists])

theorem count_satisfies_property_M (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.field_lifting_and_implicit_function ((a.tensor_X_extension v₀ c q).flat_set_T (constrained_T_function a v₀ c q D)) := by
  refine field_lifting_and_implicit_function.relation_via_coupling_and_uniqueness ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (nonzero_implies_consistency_on_D a v₀ c q h0)).symm, (extend_of a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [nonzero_implies_consistency_on_D a v₀ c q h1 p hp, nonzero_implies_consistency_on_D a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [flat_instance_indexed_norm_entropy_fiber.flat_set_T]
      rwa [constrained_T_function, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem count_nonvanishing (h0 : a.T ≠ 0) (D : Finset Q) : constrained_T_function a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [constrained_T_function]
  exact ⟨fun _ _ => rfl, hx⟩

theorem extended_structure_satisfies_property : a.field_lifting_and_implicit_function (a.tensor_X_extension v₀ c q) := by
  have := count_satisfies_property_M a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [full_set_count_equals_T] at this

def energy_of_selection (D : Finset Q) : ℝ := ((a.tensor_X_extension v₀ c q).flat_set_T (constrained_T_function a v₀ c q D)).flat_energy F

private theorem decomposition_formula_flat_instance_fiber_sigma (D : Finset Q) : energy_of_selection F a v₀ c q D =
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (a.tensor_X_extension v₀ c q).y).sup_valuation_ratio (constrained_T_function a v₀ c q D) (a.tensor_X_extension v₀ c q).wt + a.kronecker_delta_index := rfl

theorem empty_set_equals_base (h0 : a.T ≠ 0) : energy_of_selection F a v₀ c q ∅ = a.flat_energy F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.tensor_X_extension v₀ c q).flat_set_T (constrained_T_function a v₀ c q ∅)).field_lifting_and_implicit_function a :=
    field_lifting_and_implicit_function.of_finite_fibers_x Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (extend_of a v₀ c q z).le
  exact le_antisymm (field_lifting_and_implicit_function.dominates_entropy_le F h1 (count_nonvanishing a v₀ c q h0 ∅))
    (field_lifting_and_implicit_function.dominates_entropy_le F (count_satisfies_property_M a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem universal_set_equals_extended_base : energy_of_selection F a v₀ c q univ = (a.tensor_X_extension v₀ c q).flat_energy F := by
  rw [energy_of_selection, full_set_count_equals_T]; rfl

variable (c : ∀ v, a.X v → M)

def x_implies_M : ∀ v, (a.tensor_X_extension v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem insert_step_bound (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    energy_of_selection F a v₀ (c v₀) q (insert p D) ≤ energy_of_selection F a v₀ (c v₀) q D +
      ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q S (insert p D) => (a.tensor_X_extension v₀ (c v₀) q).y v) -
        eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q S D => (a.tensor_X_extension v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have chi_exists : ∀ z, constrained_T_function a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ disj_sum_index_set a v₀ (c v₀) q S D,
      x_implies_M a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [constrained_T_function, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact nonzero_implies_consistency_on_D a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, constrained_T_function a v₀ (c v₀) q (insert p D) z = conditional_labeling_weight (disj_sum_index_set a v₀ (c v₀) q S D) (.inr p)
      (x_implies_M a v₀ q c) (constrained_T_function a v₀ (c v₀) q D) fun v => (z v, x_implies_M a v₀ q c v (z v)) := by
    intro z
    simp only [insert_step_count_recursion, conditional_labeling_weight]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (chi_exists z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (a.tensor_X_extension v₀ (c v₀) q).y).entropy_le_of_pointwise_function_domination
    (fun v x => (x, x_implies_M a v₀ q c v x)) hf
    (count_nonvanishing a v₀ (c v₀) q h0 _) (ws := (a.tensor_X_extension v₀ (c v₀) q).wt)
    (wt := fun v x => (a.tensor_X_extension v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := slice_fiber_entropy_decomposition.bound_with_log_card F.tovaluation_class_entropy_decomposition_determinant_3 (S := disj_sum_index_set a v₀ (c v₀) q S D) (c := x_implies_M a v₀ q c)
    (count_nonvanishing a v₀ (c v₀) q h0 D) (a.tensor_X_extension v₀ (c v₀) q).y (a.tensor_X_extension v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v boolean_component_weight => (chi_exists x hx u hu).trans (chi_exists x hx v boolean_component_weight).symm)
    (.inr p)
  rw [flat_mean_sup_projection_equals_g F, flat_mean_sup_projection_equals_g F, ← support_insert_decomposition] at h2
  simp only [decomposition_formula_flat_instance_fiber_sigma]
  linarith

theorem entropy_bound_with_log_card_flat_instance_fiber_sigma (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.tensor_X_extension v₀ (c v₀) q).flat_energy F ≤ a.flat_energy F +
      (eval_subst_valuation (Sum.elim (fun v : S => a.y v) q) - eval_subst_valuation fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← universal_set_equals_extended_base, ← full_support_cardinality_decomposition a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [empty_set_equals_base F a v₀ _ q h0, empty_support_cardinality_identity]; simp
  | @insert p D _ ih => linarith [insert_step_bound F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem entropy_insertion_lower_bound (D : Finset Q) {p : Q} (hp : p ∉ D) : energy_of_selection F a v₀ (c v₀) q D +
    ((eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q univ (insert p D) => (a.tensor_X_extension v₀ (c v₀) q).y v) -
      eval_subst_valuation fun v : disj_sum_index_set a v₀ (c v₀) q univ D => (a.tensor_X_extension v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    energy_of_selection F a v₀ (c v₀) q (insert p D) := by
  classical
  have h_prop_6 : ∀ x x' : ∀ v, (a.tensor_X_extension v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      constrained_T_function a v₀ (c v₀) q D x = constrained_T_function a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [constrained_T_function, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.tensor_X_extension v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.tensor_X_extension v₀ (c v₀) q).X v × M → (a.tensor_X_extension v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := entropy_increment_bound F ρ' (count_nonvanishing a v₀ (c v₀) q h0 D) (fun g x => by
      unfold constrained_T_function
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.tensor_X_extension v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (disj_sum_index_set a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') boolean_component_weight x m
      · exact (boolean_component_weight (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact h_prop_6 _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => boolean_component_weight (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) boolean_component_weight m; exacts [(boolean_component_weight (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (x_implies_M a v₀ q c) hc (a.tensor_X_extension v₀ (c v₀) q).y (.inr p)
  have hR := (of_slice_fiber_entropy_decomposition (c := x_implies_M a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v boolean_component_weight => by rw [mem_singleton.1 hu, mem_singleton.1 boolean_component_weight]) (.inr p)).equiv_nonzero_T
    (count_nonvanishing a v₀ (c v₀) q h0 D)
  have hf : ∀ z, conditional_labeling_weight {.inl v₀} (.inr p) (x_implies_M a v₀ q c) (constrained_T_function a v₀ (c v₀) q D) z =
      constrained_T_function a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [insert_step_count_recursion, h_prop_6 (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [conditional_labeling_weight, x_implies_M, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_3 (a.tensor_X_extension v₀ (c v₀) q).y).entropy_le_of_pointwise_function_domination f hf hR
    (ws := fun v x => (a.tensor_X_extension v₀ (c v₀) q).wt v x.1) (wt := (a.tensor_X_extension v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← support_insert_decomposition] at h1
  simp only [decomposition_formula_flat_instance_fiber_sigma]
  linarith

theorem entropy_lower_bound_modified : a.flat_energy F + (eval_subst_valuation (Sum.elim a.y q) - eval_subst_valuation a.y) * Real.log (Fintype.card M) ≤
    (a.tensor_X_extension v₀ (c v₀) q).flat_energy F := by
  have e1 : eval_subst_valuation (Sum.elim a.y q) = eval_subst_valuation (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    range_eq_2 _ _ (by ext; simp [Sum.exists])
  have e2 : eval_subst_valuation a.y = eval_subst_valuation fun v : (univ : Finset a.V) => a.y v := range_eq_2 _ _ (by ext; simp)
  rw [e1, e2, ← universal_set_equals_extended_base, ← full_support_cardinality_decomposition a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [empty_set_equals_base F a v₀ _ q h0, empty_support_cardinality_identity]; simp
  | @insert p D hp ih => linarith [entropy_insertion_lower_bound F a v₀ q c ρ h0 hT hw hc D hp]
end

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
