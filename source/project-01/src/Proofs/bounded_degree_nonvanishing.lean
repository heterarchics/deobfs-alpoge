import Proofs.bounded_degree_composition
import Proofs.tower_bound_iteration
import Proofs.transcendental_degree_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.main_existence_and_tower_bounds.computable_and_monotone
open MvPolynomial hiding funext
open bounded_degree_ideal_bounds.bounded_vanishing_limit (isometry_structure bounded_by_m prime_set)
open derivation_approximation_framework.transcendental_zariski_degree hiding mapped_sub nondegenerate_locus rank_one_matrix_map
variable {k ι : Type} [Field k] [Fintype ι]
def image_submodule_under_C (k ι σ κ : Type) [Field k] (D c : ℕ) : Prop := ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
  is_zariski_closed_up_to_degree D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → bounded_by_m c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)}
theorem mapped_sub {σ κ : Type} [Fintype σ] [Fintype κ] {D c : ℕ} (ball_norm_equivalence : valuation_bound_coefficient_valuation_bound k (D + 1) c) (l : Fintype.card ι + Fintype.card σ + Fintype.card κ + Fintype.card κ ≤ D + 1) : image_submodule_under_C k ι σ κ D c := by
  intro Z w f morphism_evaluation_at_points hw hf
  have := ball_norm_equivalence ((ι ⊕ σ) ⊕ κ) κ ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by simpa only [Fintype.card_sum] using l) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, morphism_evaluation_at_points _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] [IsAlgClosed k] [CharZero k]
theorem nondegenerate_locus (u : Finset ι) (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) {M e B : ℕ} (he : image_submodule_under_C k ι (ι ⊕ ι) ι M e) (l : M ≤ e) (H : ∀ Z, is_zariski_closed_up_to_degree e Z → p Z → depends_on_finitely_many_coords u Z → full_data_transcendence_bounded_freeness B Z) (c : ℕ) :
    c * 2 ≤ M → ∀ Z R, is_zariski_closed_up_to_degree M Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, substitution_hom u x R = 0) → full_data_transcendence_bounded_freeness (2 ^ c * (B + e + 1)) Z := by
  induction c with
  | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ c ih =>
    intro hM Z R morphism_evaluation_at_points h_orthogonal_family_z poly_f hc hR
    have lb : B + e + 1 ≤ 2 ^ c * (B + e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ', mul_assoc, two_mul]
    generalize 2 ^ c * (B + e + 1) = symmetry_condition at ih lb ⊢
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → full_data_transcendence_bounded_freeness symmetry_condition {x ∈ Z | substitution_hom u x S = 0} := fun S s0 hS => ih (by omega) _ S
      (fun x hx => ⟨morphism_evaluation_at_points x fun A a b => hx A (by omega) fun y hy => b y hy.1, substitution_hom_zero_from_degree_bound u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) h_orthogonal_family_z) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .nil_list fun x hx => (un.map (substitution_hom u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := image_of_e_as_finset d0
        exact (H Z (morphism_evaluation_at_points.mono l) h_orthogonal_family_z ⟨q, fun z => poly_f (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := shift_deriv none R
      have d2 := to_nat_primrec poly_f un
      have bound_card_product_function_space : is_zariski_closed_up_to_degree e (isometry_structure {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (morphism_evaluation_at_points.mono (by omega)) ((degree_2 _ (gen_total_degree_bound u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, gen_map_ring_hom, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← substitution_hom_eq_zero_iff] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : isometry_structure {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => morphism_evaluation_at_points x fun A _ b => hx A fun y hy => b y hy.1
      have g : full_data_transcendence_bounded_freeness symmetry_condition (isometry_structure {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}) := by
        by_cases d : depends_on_finitely_many_coords u {x ∈ Z | substitution_hom u x (pderiv none R) ≠ 0}
        · exact (H _ bound_card_product_function_space (hp _ _ le h_orthogonal_family_z) (d.imp fun q hq => ⟨hq.1, fun x hx => substitution_hom_zero_from_degree_bound u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, choice_alpha_exponential_bound⟩ := join_adjoin_refinement u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (choice_alpha_exponential_bound A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            bound_card_product_function_space.mono (by omega)⟩
      convert g.stab_union (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul poly_f
      have index_three := right_ne_zero_of_mul poly_f
      have d1 := to_nat_primrec a0 ha
      have d2 := to_nat_primrec index_three hb
      rw [totalDegree_mul_of_isDomain a0 index_three] at hc
      convert (sub a a0 (by omega)).stab_union (sub b index_three (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem rank_one_matrix_map {g₀ : ℕ → ℕ} (ball_norm_equivalence : ∀ σ, valuation_bound_coefficient_valuation_bound k σ (g₀ σ)) (T n : ℕ) : ∀ δ, 7 * Fintype.card ι + 2 ≤ δ → (weighted_root_sum g₀)^[n] δ ≤ T → ∀ Z : Set (ι → k), is_zariski_closed_up_to_degree δ Z → {u | ¬ depends_on_finitely_many_coords u Z}.ncard < n → full_data_transcendence_bounded_freeness (mollified_bound T n) Z := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro δ hδ hT Z morphism_evaluation_at_points hn
    have he : image_submodule_under_C k ι (ι ⊕ ι) (Option (ι ⊕ ι)) δ (g₀ (δ + 1)) := mapped_sub (ball_norm_equivalence _) (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    have h_lattice_le_t : weighted_root_sum g₀ δ ≤ T := (combine_x g₀ n _).trans hT
    have iterated_schwartz_lemma_alg_closed : δ + (g₀ (δ + 1) + 1) * 2 ≤ weighted_root_sum g₀ δ := Nat.le_add_left _ _
    have h2 : image_submodule_under_C k ι (ι ⊕ ι) ι (δ + (g₀ (δ + 1) + 1) * 2) (weighted_root_sum g₀ δ) := fun Z w f a b d x hx =>
      mapped_sub (ball_norm_equivalence _) (by simp only [Fintype.card_sum]; omega) Z w f a b d x fun A q => hx A (q.trans (Nat.le_add_right _ _))
    have hB := fun u : Finset ι => nondegenerate_locus u (fun Z : Set (ι → k) => ({v | ¬ depends_on_finitely_many_coords v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (ratio_le_sum_cross : ¬ depends_on_finitely_many_coords v W) (d : depends_on_finitely_many_coords v Z) =>
        ratio_le_sum_cross (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h) h2 iterated_schwartz_lemma_alg_closed
      (fun Z a b d => ih _ (by omega) hT Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (g₀ (δ + 1) + 1) (Nat.le_add_left _ _)
    by_cases d : depends_on_finitely_many_coords ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .nil_list fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [substitution_hom, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, max_valuation⟩ := Set.exists_max_image {u | ¬ depends_on_finitely_many_coords u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, poly_f, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (max_valuation _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => poly_f (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) morphism_evaluation_at_points (by simp) (fun o => (gen_total_degree_bound u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (by omega)) z
    simp only [gen_map_ring_hom, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A (morphism_evaluation_at_points.mono (by omega)) ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (substitution_hom_eq_zero_iff u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (construct_submodule_family (by omega) h_lattice_le_t n))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (substitution_hom_eq_zero_iff u x R).1 (hR x hx) s

end transcendence_main_conjectures.main_existence_and_tower_bounds.computable_and_monotone
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
open MvPolynomial
theorem universal_degree_implies_target : transcendence_main_conjectures.assumption_chain_four := by
  rintro ⟨c, hc, ball_norm_equivalence⟩
  refine ⟨_, computable_tower_composition hc, ?_⟩
  rintro σ k _ _ _ N l Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := computable_and_monotone.rank_one_matrix_map (fun s => ball_norm_equivalence s k) _ (2 ^ σ + 1) (7 * σ + 2) (by rw [Fintype.card_fin]; omega) le_rfl Z
    (fun x hx => e.ge fun A hA => hx A ((hT A hA).trans (by omega)) fun y hy => e.le hy A hA) (Nat.lt_succ_of_le ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
      exact Nat.pow_le_pow_right two_pos l)))
  generalize mollified_bound _ _ = B at h1 h3 ⊢
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩
end transcendence_main_conjectures.main_existence_and_tower_bounds
