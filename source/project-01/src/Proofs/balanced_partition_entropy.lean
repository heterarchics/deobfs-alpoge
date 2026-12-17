module

public import Proofs.size_index_type_instances
import Proofs.index_agreement_congruence
import Proofs.uniform_fiber_cardinality
import Proofs.fiber_image_cardinality
import Proofs.step_function_integral_3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

abbrev additive_characteroid_structure (I : Finset Nat_index_type) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : Nat_index_type))

def evaluation_continuity_factorization (I : Finset Nat_index_type) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → additive_characteroid_structure I // ∀ a, #{i | ω i = a} * Fintype.card (additive_characteroid_structure I) = 2 ^ j}

instance (I : Finset Nat_index_type) (j : ℕ) : Fintype (evaluation_continuity_factorization I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset Nat_index_type) (j : ℕ) : DecidableEq (evaluation_continuity_factorization I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev admissible_sequence_structure (I : Finset Nat_index_type) (j : ℕ) : Type := Fin (2 ^ j) → Finset (additive_characteroid_structure I)

variable {I J : Finset Nat_index_type} {j : ℕ}

open Classical in
def mk_word (Y : tree_node_tree_pullback_submodule Nat_index_type) (a : additive_characteroid_structure I) : Finset (additive_characteroid_structure I) := univ.filter fun b => Y (embedding_difference_extension I a) (embedding_difference_extension I b)

def evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y : tree_node_tree_pullback_submodule Nat_index_type) (ω : evaluation_continuity_factorization I j) : admissible_sequence_structure I j := fun i => mk_word Y (ω.1 i)

def entropy_of_partition (Y : tree_node_tree_pullback_submodule Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : ℝ :=
  Real.log #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → admissible_sequence_structure I j))

def relation_module (I : Finset Nat_index_type) (j : ℕ) : ℝ := Real.log (Fintype.card (evaluation_continuity_factorization I j))

def eval_option_pl_u (j : ℕ) : ℝ := √(2 / 2 ^ j)

def scaled_entropy_integral (x : path_2 Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : ℝ := eval_option_pl_u j / 2 * ∫ t in Set.Ioi (0 : ℝ), entropy_of_partition (x t) I j

def eventually_constant_on_set (x : path_2 Nat_index_type) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem evaluation_continuity_factorization.module_set_closed_smul (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) (a : additive_characteroid_structure I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (additive_characteroid_structure I) = 2 ^ j := uniform_fiber_cardinality.dense_kernel_structure.uniform_fiber_perm_domain ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (evaluation_continuity_factorization I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.module_set_closed_smul g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem evaluation_continuity_factorization.smul_balanced_partition_eval (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem evaluation_continuity_factorization.perm_smul_eval (Y : tree_node_tree_pullback_submodule Nat_index_type) (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) :
    (g • ω).approximation_step_frobenius_approximation_convergence Y = fun i => ω.approximation_step_frobenius_approximation_convergence Y (g⁻¹ i) := rfl

theorem evaluation_continuity_factorization.resultant_subring_membership (h : I ⊆ J) (ω : evaluation_continuity_factorization J j) (a : additive_characteroid_structure I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (additive_characteroid_structure I) = 2 ^ j :=
  uniform_fiber_cardinality.dense_kernel_structure.map ω.2 (uniform_fiber_cardinality.restriction_uniform_fiber h fun n : Nat_index_type => Fin (class_with_size_at_least_two.size n)) a

def evaluation_continuity_factorization.project_x (h : I ⊆ J) (ω : evaluation_continuity_factorization J j) : evaluation_continuity_factorization I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.resultant_subring_membership h⟩

private theorem card_eq_two_pow_indexed_norm_entropy_fiber : Fintype.card (additive_characteroid_structure I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_fin_two_pow_factorization (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (additive_characteroid_structure I) := by
  rw [Fintype.card_fin, card_eq_two_pow_indexed_norm_entropy_fiber, ← pow_add, Nat.sub_add_cancel h]

private theorem apply_eq_self_x (a : additive_characteroid_structure I) (n : I) : embedding_difference_extension I a n = a n := dite_eq_left n.2

private theorem monomial_key_cast_succ_injective : Function.Injective (embedding_difference_extension I : additive_characteroid_structure I → coordinate_function_space Nat_index_type) := fun a b e =>
  funext fun n => by rw [← apply_eq_self_x a, e, apply_eq_self_x]

private theorem mk_word_eq_iff {Y : tree_node_tree_pullback_submodule Nat_index_type} {a b : additive_characteroid_structure I} : mk_word Y a = mk_word Y b ↔ Y (embedding_difference_extension I a) (embedding_difference_extension I b) := by
  simp only [mk_word, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem evaluation_continuity_factorization.eval_eq_iff_pointwise_relation {Y : tree_node_tree_pullback_submodule Nat_index_type} {ω ω' : evaluation_continuity_factorization I j} :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ ∀ i, Y (embedding_difference_extension I (ω.1 i)) (embedding_difference_extension I (ω'.1 i)) := by
  simp only [funext_iff, evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence, mk_word_eq_iff]

theorem evaluation_continuity_factorization.tower_morphism_exists (h : #I ≤ j) : Nonempty (evaluation_continuity_factorization I j) := by
  obtain ⟨ω, hω⟩ := uniform_fiber_cardinality.uniform_fiber_exists (card_fin_two_pow_factorization h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (evaluation_continuity_factorization I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := uniform_fiber_cardinality.dense_kernel_structure.uniform_fiber_equiv_by_perm ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_finset_witness {x : path_2 Nat_index_type} (hx : x.exact_normal_structure) : ∃ E, eventually_constant_on_set x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : tree_node_tree_pullback_submodule Nat_index_type) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra kernel_nonzero
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have select_local_pick_structure : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => kernel_nonzero <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, select_local_pick_structure⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ select_local_pick_structure
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem eventually_constant_on_set.mono {x : path_2 Nat_index_type} {E E' : Finset ℝ} (h : eventually_constant_on_set x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    eventually_constant_on_set x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem evaluation_continuity_factorization.eval_bot_injective : Function.Injective (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence ⊥ : evaluation_continuity_factorization I j → admissible_sequence_structure I j) :=
  fun _ _ e => Subtype.ext (funext fun i => monomial_key_cast_succ_injective (evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.1 e i))

theorem evaluation_continuity_factorization.eval_monotone_preserves_eq {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (h : Y ≤ Y') {ω ω' : evaluation_continuity_factorization I j} (e : ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y) :
    ω.approximation_step_frobenius_approximation_convergence Y' = ω'.approximation_step_frobenius_approximation_convergence Y' :=
  evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.2 fun i => h (evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.1 e i)

theorem evaluation_continuity_factorization.eval_eq_iff_restricted_eval_eq (h : I ⊆ J) {Y : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (ω ω' : evaluation_continuity_factorization J j) :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ (ω.project_x h).approximation_step_frobenius_approximation_convergence Y = (ω'.project_x h).approximation_step_frobenius_approximation_convergence Y := by
  have hres (η : evaluation_continuity_factorization J j) (i) : Y (embedding_difference_extension J (η.1 i)) (embedding_difference_extension I ((η.project_x h).1 i)) :=
    hY (theta_non_degenerate.agrees_on_finset_iff.2 fun n hn => (apply_eq_self_x _ ⟨n, h hn⟩).trans (apply_eq_self_x ((η.project_x h).1 i) ⟨n, hn⟩).symm)
  simp only [evaluation_continuity_factorization.eval_eq_iff_pointwise_relation]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem top_is_zero_indexed_norm_entropy_fiber : entropy_of_partition ⊤ I j = 0 := by
  have h : #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence ⊤ : evaluation_continuity_factorization I j → admissible_sequence_structure I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.2 fun _ => trivial
  rw [entropy_of_partition]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem approximation_bound_indexed_norm_entropy_fiber (I : Finset Nat_index_type) : ∃ C : ℝ, ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) (j : ℕ), #I ≤ j →
    |entropy_of_partition Y I j - 2 ^ j * zero_adjoined_range I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (additive_characteroid_structure I), fun Y j hj => ?_⟩
  have h := uniform_fiber_cardinality.log_image_close_to_expectation (by positivity) (card_fin_two_pow_factorization hj) (mk_word Y : additive_characteroid_structure I → Finset (additive_characteroid_structure I))
  have almost_every : (uniform_fiber_cardinality.feasible_set_def (Fin (2 ^ j)) (additive_characteroid_structure I) (2 ^ j)).image (mk_word Y ∘ ·) =
      univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → admissible_sequence_structure I j) := by
    ext z
    simp only [mem_image, uniform_fiber_cardinality.finset_membership_iff, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have aeval_gen_zero (a : additive_characteroid_structure I) : ({b | mk_word Y b = mk_word Y a} : Finset (additive_characteroid_structure I)) = mk_word Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, mk_word_eq_iff]
    simp only [mk_word, mem_filter, mem_univ, true_and]
  have nonvanishing_log_representation : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, almost_every] at h
  simp only [aeval_gen_zero, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem partition_formula {x : path_2 Nat_index_type} (hx : x.exact_normal_structure) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : eventually_constant_on_set x (univ.image fun α : Fin n => e α.succ)) (I : Finset Nat_index_type) (j : ℕ) :
    scaled_entropy_integral x I j = eval_option_pl_u j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * entropy_of_partition (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have reduce_polynomial_identity_to_S (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [scaled_entropy_integral, ← h0, (uniform_fiber_cardinality.step_function_integrability_uniform_fiber_cardinality e he.monotone (fun α => entropy_of_partition (x (e α.succ)) I j)
    (fun α t ht => by rw [reduce_polynomial_identity_to_S α t ht]) fun t ht => by rw [htop t ht, top_is_zero_indexed_norm_entropy_fiber]).2]

theorem chain_factorization (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → tree_node_tree_pullback_submodule Nat_index_type) (hY : Monotone Y) (h0 : Y 0 ≤ submodule_family_from_aux I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : evaluation_continuity_factorization I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = entropy_of_partition (Y i.castSucc) I j - entropy_of_partition (Y i.succ) I j) ∧
      ∀ m ω ω', ω.approximation_step_frobenius_approximation_convergence (Y m) = ω'.approximation_step_frobenius_approximation_convergence (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := evaluation_continuity_factorization.tower_morphism_exists hj
  have hinv (m) : uniform_fiber_cardinality.equivariance_preserving (Equiv.Perm (Fin (2 ^ j))) (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y m) : evaluation_continuity_factorization I j → admissible_sequence_structure I j) :=
    fun g ω ω' => by
      simp only [evaluation_continuity_factorization.eval_eq_iff_pointwise_relation, evaluation_continuity_factorization.smul_balanced_partition_eval]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y 0) : evaluation_continuity_factorization I j → admissible_sequence_structure I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (apply_eq_self_x _ n).symm.trans <|
      (theta_non_degenerate.agrees_on_finset_iff.1 (h0 (evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.1 e i)) n n.2).trans (apply_eq_self_x _ n)
  obtain ⟨n, e, hn, he⟩ := uniform_fiber_cardinality.chain_factorization (fun m => (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y m) : evaluation_continuity_factorization I j → admissible_sequence_structure I j)) hinv
    (fun i _ _ => evaluation_continuity_factorization.eval_monotone_preserves_eq (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => evaluation_continuity_factorization.eval_eq_iff_pointwise_relation.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y m) : evaluation_continuity_factorization I j → admissible_sequence_structure I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have quadratic_form_real_part_nonnegativity : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [entropy_of_partition, entropy_of_partition, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 quadratic_form_real_part_nonnegativity) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem renaming_permutation_lift {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (additive_characteroid_structure I), ∀ a, embedding_difference_extension I (τ a) = g (embedding_difference_extension I a) := by
  let f (a : additive_characteroid_structure I) : additive_characteroid_structure I := fun n => g (embedding_difference_extension I a) n
  have hf (a) : embedding_difference_extension I (f a) = g (embedding_difference_extension I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact apply_eq_self_x (f a) ⟨n, hn⟩
    · rw [theta_non_degenerate.agree_off_iff.1 (hg.1 _) n hn, embedding_difference_extension, embedding_difference_extension, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => monomial_key_cast_succ_injective (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem renaming_preserves {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : evaluation_continuity_factorization I j ≃ evaluation_continuity_factorization I j, ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) ω ω',
      (e ω).approximation_step_frobenius_approximation_convergence (Y.move g) = (e ω').approximation_step_frobenius_approximation_convergence (Y.move g) ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y := by
  obtain ⟨τ, hτ⟩ := renaming_permutation_lift hg
  let act (σ : Equiv.Perm (additive_characteroid_structure I)) (ω : evaluation_continuity_factorization I j) : evaluation_continuity_factorization I j := ⟨fun i => σ (ω.1 i), uniform_fiber_cardinality.dense_kernel_structure.uniform_fiber_perm_codomain ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [evaluation_continuity_factorization.eval_eq_iff_pointwise_relation, evaluation_continuity_factorization.eval_eq_iff_pointwise_relation]
  refine forall_congr' fun i => ?_
  change (Y.move g) (embedding_difference_extension I (τ (ω.1 i))) (embedding_difference_extension I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, theta_non_degenerate.move_iff_symm, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming_subset_extension {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  theta_non_degenerate.renaming_subset_extension hg h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
