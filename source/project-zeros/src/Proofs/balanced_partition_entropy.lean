module

public import Proofs.size_index_type_instances
import Proofs.agreement_on_index_sets
import Proofs.fiber_cardinality_bound
import Proofs.fiber_image_cardinality
import Proofs.step_function_integrability

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

abbrev indexed_fin_tuple (I : Finset Nat_index_type) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : Nat_index_type))

def evaluation_continuity_factorization (I : Finset Nat_index_type) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → indexed_fin_tuple I // ∀ a, #{i | ω i = a} * Fintype.card (indexed_fin_tuple I) = 2 ^ j}

instance (I : Finset Nat_index_type) (j : ℕ) : Fintype (evaluation_continuity_factorization I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset Nat_index_type) (j : ℕ) : DecidableEq (evaluation_continuity_factorization I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev vanishing_on_fh (I : Finset Nat_index_type) (j : ℕ) : Type := Fin (2 ^ j) → Finset (indexed_fin_tuple I)

variable {I J : Finset Nat_index_type} {j : ℕ}

open Classical in
def mk_word (Y : tree_node_tree_pullback_submodule Nat_index_type) (a : indexed_fin_tuple I) : Finset (indexed_fin_tuple I) :=
  univ.filter fun b => Y (extend_fin_fun I a) (extend_fin_fun I b)

def evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y : tree_node_tree_pullback_submodule Nat_index_type) (ω : evaluation_continuity_factorization I j) : vanishing_on_fh I j := fun i => mk_word Y (ω.1 i)

def entropy_of_partition (Y : tree_node_tree_pullback_submodule Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : ℝ :=
  Real.log #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → vanishing_on_fh I j))

def fiber_weighted_sum (I : Finset Nat_index_type) (j : ℕ) : ℝ := Real.log (Fintype.card (evaluation_continuity_factorization I j))

def log_ratio_expr (j : ℕ) : ℝ := √(2 / 2 ^ j)

def weighted_integral (x : path_x Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) : ℝ :=
  log_ratio_expr j / 2 * ∫ t in Set.Ioi (0 : ℝ), entropy_of_partition (x t) I j

def eventually_constant_on_set (x : path_x Nat_index_type) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem evaluation_continuity_factorization.fiber_cardinality_eq_two_pow (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) (a : indexed_fin_tuple I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (indexed_fin_tuple I) = 2 ^ j :=
  uniform_fiber_cardinality_2.uniform_fiber_size.uniform_cover_invariant_under_domain_perm ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (evaluation_continuity_factorization I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.fiber_cardinality_eq_two_pow g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem evaluation_continuity_factorization.perm_smul_action (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem evaluation_continuity_factorization.perm_smul_eval (Y : tree_node_tree_pullback_submodule Nat_index_type) (g : Equiv.Perm (Fin (2 ^ j))) (ω : evaluation_continuity_factorization I j) :
    (g • ω).approximation_step_frobenius_approximation_convergence Y = fun i => ω.approximation_step_frobenius_approximation_convergence Y (g⁻¹ i) := rfl

theorem evaluation_continuity_factorization.fiber_cardinality_subset (h : I ⊆ J) (ω : evaluation_continuity_factorization J j) (a : indexed_fin_tuple I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (indexed_fin_tuple I) = 2 ^ j :=
  uniform_fiber_cardinality_2.uniform_fiber_size.map (A := indexed_fin_tuple J) (B := indexed_fin_tuple I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (uniform_fiber_cardinality_2.uniform_cover_restriction (X := fun n : Nat_index_type => Fin (class_with_size_at_least_two.size n)) h) a

def evaluation_continuity_factorization.lift_to_power (h : I ⊆ J) (ω : evaluation_continuity_factorization J j) : evaluation_continuity_factorization I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.fiber_cardinality_subset h⟩

private theorem card_fin_two_pow_decomp (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (indexed_fin_tuple I) := by
  have : ∀ n : I, Fintype.card (Fin (class_with_size_at_least_two.size (n : Nat_index_type))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem embed_apply_eq_self (a : indexed_fin_tuple I) (n : I) : extend_fin_fun I a n = a n := by
  simp [extend_fin_fun]

private theorem embed_injective_indexed_norm_entropy_fiber : Function.Injective (extend_fin_fun I : indexed_fin_tuple I → coordinate_function_space Nat_index_type) :=
  fun a b h => funext fun n => by simpa [embed_apply_eq_self] using congrFun h n

private theorem quotient_eq_iff_equiv {Y : tree_node_tree_pullback_submodule Nat_index_type} {a b : indexed_fin_tuple I} :
    mk_word Y a = mk_word Y b ↔ Y (extend_fin_fun I a) (extend_fin_fun I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ mk_word Y b := by simp [mk_word]
    rw [← h] at hb
    simpa [mk_word] using hb
  · ext c
    simp only [mk_word, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem evaluation_continuity_factorization.map_eq_iff_pointwise_relation {Y : tree_node_tree_pullback_submodule Nat_index_type} {ω ω' : evaluation_continuity_factorization I j} :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ ∀ i, Y (extend_fin_fun I (ω.1 i)) (extend_fin_fun I (ω'.1 i)) := by
  simp only [evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence, funext_iff, quotient_eq_iff_equiv]

theorem evaluation_continuity_factorization.omega_S_nonempty (h : #I ≤ j) : Nonempty (evaluation_continuity_factorization I j) := by
  obtain ⟨ω, hω⟩ := uniform_fiber_cardinality_2.uniform_cover_exists_when_divisible (card_fin_two_pow_decomp h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (evaluation_continuity_factorization I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := uniform_fiber_cardinality_2.uniform_fiber_size.fin_perm_between_subsets ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_energy_set {x : path_x Nat_index_type} (hx : x.is_admissible_path_admissible_path_inner_product) : ∃ E, eventually_constant_on_set x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun kernel_nonzero_2 => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have select_local_pick_structure : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact kernel_nonzero_2 (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact kernel_nonzero_2 (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, select_local_pick_structure⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ select_local_pick_structure
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem eventually_constant_on_set.mono {x : path_x Nat_index_type} {E E' : Finset ℝ} (h : eventually_constant_on_set x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : eventually_constant_on_set x E' :=
  ⟨h', fun s t hs hst h_k_exists_2 => h.2 s t hs hst fun e he => h_k_exists_2 e (hE he)⟩

theorem evaluation_continuity_factorization.map_bot_injective : Function.Injective (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence ⊥ : evaluation_continuity_factorization I j → vanishing_on_fh I j) :=
  fun _ _ h => Subtype.ext (funext fun i => embed_injective_indexed_norm_entropy_fiber (evaluation_continuity_factorization.map_eq_iff_pointwise_relation.1 h i))

theorem evaluation_continuity_factorization.map_eq_preserved_under_le {Y Y' : tree_node_tree_pullback_submodule Nat_index_type} (h : Y ≤ Y') {ω ω' : evaluation_continuity_factorization I j}
    (e : ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y) : ω.approximation_step_frobenius_approximation_convergence Y' = ω'.approximation_step_frobenius_approximation_convergence Y' :=
  evaluation_continuity_factorization.map_eq_iff_pointwise_relation.2 fun i => h (evaluation_continuity_factorization.map_eq_iff_pointwise_relation.1 e i)

theorem evaluation_continuity_factorization.restriction_agreement_iff (h : I ⊆ J) {Y : tree_node_tree_pullback_submodule Nat_index_type} (hY : Y.is_pull_family I) (ω ω' : evaluation_continuity_factorization J j) :
    ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y ↔ (ω.lift_to_power h).approximation_step_frobenius_approximation_convergence Y = (ω'.lift_to_power h).approximation_step_frobenius_approximation_convergence Y := by
  have k : ∀ b : indexed_fin_tuple J, Y (extend_fin_fun J b) (extend_fin_fun I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (nonzero_eval_subtype.agree_on_finset.2 fun n hn => by simp [extend_fin_fun, hn, h hn])
  simp only [evaluation_continuity_factorization.map_eq_iff_pointwise_relation]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem top_element_measure_zero : entropy_of_partition ⊤ I j = 0 := by
  have : #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence ⊤ : evaluation_continuity_factorization I j → vanishing_on_fh I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact evaluation_continuity_factorization.map_eq_iff_pointwise_relation.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [entropy_of_partition, h]

theorem measure_approximation_bound (I : Finset Nat_index_type) : ∃ C : ℝ, ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) (j : ℕ), #I ≤ j →
    |entropy_of_partition Y I j - 2 ^ j * main_entropy_bound_existence I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (indexed_fin_tuple I), fun Y j h => ?_⟩
  have key := uniform_fiber_cardinality_2.log_image_card_deviation_bound (by positivity) (card_fin_two_pow_decomp h) (mk_word Y)
  have e2 : ∀ a : indexed_fin_tuple I, ({b | mk_word Y b = mk_word Y a} : Finset _) = mk_word Y a := fun a => by
    ext b; rw [mem_filter, quotient_eq_iff_equiv]; simp [mk_word, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence Y : evaluation_continuity_factorization I j → vanishing_on_fh I j) =
      (uniform_fiber_cardinality_2.feasible_set_def _ _ (2 ^ j)).image (mk_word Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, uniform_fiber_cardinality_2.membership_in_functions_satisfying_property_k]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have eval_rename_sum_inr_eq_aeval_map : main_entropy_bound_existence I Y = univ.expect fun a => -Real.log ((mk_word Y a).dens : ℝ) := rfl
  rw [entropy_of_partition, e1, eval_rename_sum_inr_eq_aeval_map]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem partition_sum_formula {x : path_x Nat_index_type} (hx : x.is_admissible_path_admissible_path_inner_product) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : eventually_constant_on_set x (univ.image fun α : Fin n => e α.succ)) (I : Finset Nat_index_type) (j : ℕ) :
    weighted_integral x I j =
      log_ratio_expr j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * entropy_of_partition (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold weighted_integral
  rw [← h0, (uniform_fiber_cardinality_2.integrable_step_function_uniform_fiber_cardinality e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, height_of_finite_family_nonneg⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (height_of_finite_family_nonneg.ge.trans (hI.mono (le_max_right _ _))), top_element_measure_zero]

theorem exists_extension_mod_p_pow (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → tree_node_tree_pullback_submodule Nat_index_type) (hY : Monotone Y)
    (h0 : Y 0 ≤ rescaled_eta I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : evaluation_continuity_factorization I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = entropy_of_partition (Y i.castSucc) I j - entropy_of_partition (Y i.succ) I j) ∧
      ∀ m ω ω', ω.approximation_step_frobenius_approximation_convergence (Y m) = ω'.approximation_step_frobenius_approximation_convergence (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := evaluation_continuity_factorization.omega_S_nonempty hj
  obtain ⟨n, e, hn, he⟩ := uniform_fiber_cardinality_2.exists_extension_mod_p_pow (X := evaluation_continuity_factorization I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y m))
    (fun m g ω ω' => by
      show (g • ω).approximation_step_frobenius_approximation_convergence (Y m) = (g • ω').approximation_step_frobenius_approximation_convergence (Y m) ↔ ω.approximation_step_frobenius_approximation_convergence (Y m) = ω'.approximation_step_frobenius_approximation_convergence (Y m)
      rw [evaluation_continuity_factorization.map_eq_iff_pointwise_relation, evaluation_continuity_factorization.map_eq_iff_pointwise_relation]
      exact ⟨fun h i => by simpa [evaluation_continuity_factorization.perm_smul_action] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => evaluation_continuity_factorization.map_eq_preserved_under_le (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [embed_apply_eq_self] using nonzero_eval_subtype.agree_on_finset.1 (h0 (evaluation_continuity_factorization.map_eq_iff_pointwise_relation.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact evaluation_continuity_factorization.map_eq_iff_pointwise_relation.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (evaluation_continuity_factorization.approximation_step_frobenius_approximation_convergence (Y m) : evaluation_continuity_factorization I j → vanishing_on_fh I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [entropy_of_partition, entropy_of_partition, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem renaming_perm_induced {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (indexed_fin_tuple I), ∀ a, extend_fin_fun I (τ a) = g (extend_fin_fun I a) := by
  have key : ∀ a : indexed_fin_tuple I, extend_fin_fun I (fun n : I => g (extend_fin_fun I a) n) = g (extend_fin_fun I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [extend_fin_fun, hn]
      · simp [extend_fin_fun, hn, nonzero_eval_subtype.agree_outside_finset.1 (hg.1 (extend_fin_fun I a)) n hn]
  have inj : Function.Injective fun a : indexed_fin_tuple I => fun n : I => g (extend_fin_fun I a) n :=
    fun a b h => embed_injective_indexed_norm_entropy_fiber (g.injective (by
      rw [← key a, ← key b]; exact congrArg (extend_fin_fun I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem renaming_equiv_preserves_agreement {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : evaluation_continuity_factorization I j ≃ evaluation_continuity_factorization I j, ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) ω ω',
      (e ω).approximation_step_frobenius_approximation_convergence (Y.move g) = (e ω').approximation_step_frobenius_approximation_convergence (Y.move g) ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y := by
  obtain ⟨τ, hτ⟩ := renaming_perm_induced hg
  let f (τ : Equiv.Perm (indexed_fin_tuple I)) (ω : evaluation_continuity_factorization I j) : evaluation_continuity_factorization I j :=
    ⟨fun i => τ (ω.1 i), uniform_fiber_cardinality_2.uniform_fiber_size.uniform_cover_invariant_under_codomain_perm ω.2 τ⟩
  let e : evaluation_continuity_factorization I j ≃ evaluation_continuity_factorization I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [evaluation_continuity_factorization.map_eq_iff_pointwise_relation, he, hτ, nonzero_eval_subtype.move_iff_symm, Equiv.symm_apply_apply]⟩

theorem renaming_superset {g : Equiv.Perm (coordinate_function_space Nat_index_type)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  nonzero_eval_subtype.renaming_superset hg h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
