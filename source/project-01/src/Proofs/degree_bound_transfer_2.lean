import Proofs.analytic_family_properties
import Proofs.predicate_context_operations
import Proofs.bounded_vanishing_degree

set_option autoImplicit false
noncomputable section
namespace degree_bound_transfer.main_existence_and_tower_bounds
open MvPolynomial Filter special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure
open bounded_degree_ideal_bounds.bounded_vanishing_limit (isometry_structure variety_of_ideal bounded_by_m)
open arithmetical_definability (algebraic_element prime_filter_property_arithmetical_definability generic_prime_ideal_condition_arithmetical_definability)
section
variable {ι κ α : Type}
def number_field_discriminant_height_bounds (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : place_type_measure_minkowski_constructions κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, algebraic_element n T S ∧ (∃ y, y ∈ S) ∧ arithmetical_definability.prime_set n (insert x S)

theorem snd (prime_filter_conclusion : prime_filter_property_arithmetical_definability) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, number_field_discriminant_height_bounds n T x) : bounded_by_m c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (prime_filter_conclusion _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem prime_filter_extension (P : Ideal (place_type_measure_minkowski_constructions ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), reduction_valuation_roth.witt_ideal ℂ y = P := by
  let f : place_type_measure_minkowski_constructions ι →ₐ[ℂ] FractionRing (place_type_measure_minkowski_constructions ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [reduction_valuation_roth.witt_ideal, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := place_type_measure_minkowski_constructions ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def is_good_system : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), ring_like_structure_on_relation U Z → ∀ᶠ b in atTop, algebraic_element b U Z
theorem transfer_ideal_transfer (dom : filter_map_eval_ratio) (generic_prime_ideal_filter_property : generic_prime_ideal_condition_arithmetical_definability) (cs : is_good_system) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → place_type_measure_minkowski_constructions ι) (w : place_type_measure_minkowski_constructions ι) (x : κ → ℂ) : ∀ᶠ n in atTop, number_field_discriminant_height_bounds n ((· ∘ π) '' variety_of_ideal q w) x := by
  by_cases h : x ∈ isometry_structure ((· ∘ π) '' variety_of_ideal q w)
  swap
  · simp only [isometry_structure, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (place_type_measure_minkowski_constructions ι) := ⟨⟨{F | ∃ f : place_type_measure_minkowski_constructions κ, eval x f ≠ 0 ∧ ∀ y ∈ variety_of_ideal q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, index_encoding⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (variety_of_ideal q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace index_encoding := Set.disjoint_left.1 index_encoding
  obtain ⟨Ω, _, _, y, rfl⟩ := prime_filter_extension P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : place_type_measure_minkowski_constructions ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : place_type_measure_minkowski_constructions ι) / aeval y (1 : place_type_measure_minkowski_constructions ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (reduction_valuation_roth.witt_ideal ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : variety_of_ideal q w ∈ gen (reduction_valuation_roth.witt_ideal ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => index_encoding m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v ratio_le_sum_cross => ratio_le_sum_cross.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' variety_of_ideal q w | ∀ A ∈ (reduction_valuation_roth.witt_ideal ℂ (y ∘ π) : Set (place_type_measure_minkowski_constructions κ)), eval u A = 0} ∈ gen (reduction_valuation_roth.witt_ideal ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (reduction_valuation_roth.witt_ideal ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (generic_prime_ideal_filter_property κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine index_encoding (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem subgroup_map {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → place_type_measure_minkowski_constructions ι) (w : place_type_measure_minkowski_constructions ι)
    (b : bounded_by_m c ((· ∘ (f ∘ π ∘ e)) '' variety_of_ideal (fun a => rename f (q a)) (rename f w))) : bounded_by_m c ((· ∘ π) '' variety_of_ideal q w) := by
  have m : ∀ z, z ∈ variety_of_ideal (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ variety_of_ideal q w := fun z => by simp only [variety_of_ideal, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev galois_setting (n : ℕ) := Fin n → Option (Fin n)
abbrev partial_function_with_tag_type (n : ℕ) := galois_setting n × galois_setting n ⊕ galois_setting n ⊕ Fin n
def composed_polynomial_image_set {n : ℕ} (v : partial_function_with_tag_type n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' variety_of_ideal (fun w => mv_poly_from_option_function fun w' => v (.inl (w, w'))) (mv_poly_from_option_function ((v ∘ .inr) ∘ .inl))
def iteration_data {n : ℕ} (b : ℕ) (v : partial_function_with_tag_type n → ℂ) : Prop := ∀ π, number_field_discriminant_height_bounds b (composed_polynomial_image_set v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : full_closure_structure) (E : arithmetical_definability.transfer_principle_families.transfer_principle_statement_transfer_principle_families) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {N n : Γ.α → ℕ}
include K
theorem param_power (hN : prime_ideal_with_homogeneous_conditions Γ N) {v : ∀ a, partial_function_with_tag_type (N a) → ℂ} (ratio_le_sum_cross : vec_2 Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : flatness_data Γ π) : valuation_compatible_data Γ fun a => composed_polynomial_image_set (v a) (π a) := by
  have t := filtered_measure K hN
  have scaled_product_as_nonneg_real : adic_completion_fundamentals Γ fun a => galois_setting (N a) := ((K.bprime_vanishes_on_shifted_rep Γ _ (fun _ => Unit) N).2.2.1 ((K.bprime_vanishes_on_shifted_rep Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := index_map_apply K Γ fun a => Fin (N a)
  have period_matrix_col0 := left_projection_relation K (Γ.element_family_pullback_morphism fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.bprime_vanishes_on_shifted_rep ((Γ.element_family_pullback_morphism fun a => Fin (N a)).index_reindexing_map fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (value_function_pullback_along_sigma K period_matrix_col0 (value_function_pullback_along_sigma K w hπ :) :)
    (snd_on_left_injection K (Γ.element_family_pullback_morphism fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : vec_2 (Γ.element_family_pullback_morphism fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (analytic_apply_shift K period_matrix_col0 (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ fun a => Fin (N a)) d :)
  have u := left_projection_relation K Γ fun a => galois_setting (N a)
  have u1 := left_projection_relation K (Γ.index_reindexing_map fun a => galois_setting (N a)) fun z => galois_setting (N z.1)
  have c : vec_2 (Γ.index_reindexing_map fun a => galois_setting (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (analytic_apply_shift K u1 (analytic_shift_preservation K u (arithmetical_definability.analytic_family_properties_2.family_restrict_to_inl K ratio_le_sum_cross :) :) (vec_val_pair K (value_function_pullback_along_sigma K u1 (snd_on_left_injection K Γ fun a => galois_setting (N a)) :) (snd_on_left_injection K (Γ.index_reindexing_map fun a => galois_setting (N a)) fun z => galois_setting (N z.1)) :) :)
  have q : arithmetical_definability.analytic_family_properties_2.bounded_degree_submodule_graded_submodule_complex_bounds Γ fun a w => mv_poly_from_option_function fun w' => v a (.inl (w, w')) := ((K.map_aeval_2 _ _ (indexed_family_pullback_along_sigma K u t :)).1 _ (value_function_pullback_along_sigma K u hN :)).2.1 _ c
  have r := ((K.map_aeval_2 _ _ t).1 _ hN).2.1 _ (arithmetical_definability.analytic_family_properties_2.family_restrict_to_inl K (arithmetical_definability.analytic_family_properties_2.family_restrict_to_inr K ratio_le_sum_cross :) :)
  have s : valuation_compatible_data Γ fun a => variety_of_ideal (fun w => mv_poly_from_option_function fun w' => v a (.inl (w, w'))) (mv_poly_from_option_function ((v a ∘ .inr) ∘ .inl)) :=
    (and_of_pred K (prop_val_forall_sigma_left K (indexed_family_pullback_along_sigma K w scaled_product_as_nonneg_real :) (eq K (arithmetical_definability.analytic_family_properties_2.eval_constant_coeff K t q :) (constant_bound_in_T K _))) (analytic_not K (eq K r.2 (constant_bound_in_T K _))) :)
  exact arithmetical_definability.predicate_morphism_family_closure.image_preserves_family K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem pointwise_family_implies_global {κ : Γ.α → Type} [∀ a, has_injective_code (κ a)] [∀ a, Fintype (κ a)] (t : adic_completion_fundamentals Γ κ) (hn : prime_ideal_with_homogeneous_conditions Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : valuation_compatible_data Γ T) {x : ∀ a, κ a → ℂ} (hx : vec_2 Γ x) :
    formula_in_context Γ fun a => number_field_discriminant_height_bounds (n a) (T a) (x a) := by
  refine analytic_or K (arithmetical_definability.analytic_family_properties_2.extend_cd_zero_one K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ arithmetical_definability.prime_set (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := indexed_family_pullback_along_sigma K m t
    exact (and_of_pred K (prop_val_forall_sigma_complex_left K t' (implies_of_pred K (pS K m hT :) (eq K hA.2 (constant_bound_in_T K _)))) (analytic_not K (eq K (approx_eq_base_case K t' hA (analytic_shift_preservation K m hx :) :) (constant_bound_in_T K _))) :)
  · have t' := indexed_family_pullback_along_sigma K m t
    have w := index_map_apply K Δ fun b => κ (σ b)
    have s : valuation_compatible_data Δ fun b => insert (x (σ b)) (S b) := (analytic_or K (measurable_pointwise_eq K (indexed_family_pullback_along_sigma K w t' :) (val_zero_is_zero_valuation_transfer_and_valuation_properties K Δ fun b => κ (σ b)) (analytic_shift_preservation K w (analytic_shift_preservation K m hx :) :) :) hS :)
    exact (and_of_pred K (fin4_to_finsupp K t' hS) (arithmetical_definability.analytic_family_properties_2.join_adjoin_refinement K t' E (value_function_pullback_along_sigma K m hn :) s) :)
theorem perm_invariant_family_pointwise (hN : prime_ideal_with_homogeneous_conditions Γ N) (hn : prime_ideal_with_homogeneous_conditions Γ n) {v : ∀ a, partial_function_with_tag_type (N a) → ℂ} (ratio_le_sum_cross : vec_2 Γ v) : formula_in_context Γ fun a => iteration_data (n a) (v a) := by
  have t := filtered_measure K hN
  have u := left_projection_relation K Γ fun a => Fin (N a) → Fin (N a)
  have v' := analytic_shift_preservation K u ratio_le_sum_cross
  exact (prop_val_forall_sigma_left K (((K.bprime_vanishes_on_shifted_rep Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (pointwise_family_implies_global K E (indexed_family_pullback_along_sigma K u t :) (value_function_pullback_along_sigma K u hn :) (param_power K (value_function_pullback_along_sigma K u hN :) v' (snd_on_left_injection K Γ fun a => Fin (N a) → Fin (N a)) :)
    (arithmetical_definability.analytic_family_properties_2.family_restrict_to_inr K (arithmetical_definability.analytic_family_properties_2.family_restrict_to_inr K v' :) :) :) :)

theorem main_computable_bound_theorem (L : godel_structure) (dom : filter_map_eval_ratio) (prime_filter_conclusion : prime_filter_property_arithmetical_definability) (generic_prime_ideal_filter_property : generic_prime_ideal_condition_arithmetical_definability) (cs : is_good_system) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → place_type_measure_minkowski_constructions (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → bounded_by_m c ((· ∘ π) '' variety_of_ideal q w) := by
  have hN : prime_ideal_with_homogeneous_conditions (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have ratio_le_sum_cross : vec_2 (top L) fun a (i : partial_function_with_tag_type a.1) => a.2 (has_injective_code.cd i) := K.morphism_encodability_closure.2.2.1 ((top L).index_reindexing_map fun a => partial_function_with_tag_type a.1) (fun z => has_injective_code.cd z.2) (snd_on_left_injection K (top L) fun a => partial_function_with_tag_type a.1)
  have u := left_projection_relation K (top L) fun _ => ℕ
  have f : formula_in_context ((top L).index_reindexing_map fun _ => ℕ) fun z => iteration_data z.2 (z.1.2 ∘ (has_injective_code.cd : partial_function_with_tag_type z.1.1 → ℕ)) := (perm_invariant_family_pointwise K E (value_function_pullback_along_sigma K u hN :) (snd_on_left_injection K (top L) fun _ => ℕ) (analytic_shift_preservation K u ratio_le_sum_cross :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), iteration_data b (t ∘ (has_injective_code.cd : partial_function_with_tag_type k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have embed_real_vector : ∀ (k : ℕ) (v : partial_function_with_tag_type k → ℂ), ∃ b, iteration_data b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (transfer_ideal_transfer dom generic_prime_ideal_filter_property cs π _ _ _ : ∀ᶠ b in atTop, number_field_discriminant_height_bounds b (composed_polynomial_image_set v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (embed_real_vector k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd prime_filter_conclusion fun x => ?_⟩
  have p := (K.map_aeval_2 (top L) (fun a => Fin a.1) (filtered_measure K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : galois_setting n → ℂ, w = mv_poly_from_option_function c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : galois_setting n × galois_setting n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (mv_poly_from_option_function fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (has_injective_code.cd : partial_function_with_tag_type n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp has_injective_code.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : variety_of_ideal q (mv_poly_from_option_function c') = variety_of_ideal (fun w => mv_poly_from_option_function fun w' => d (w, w')) (mv_poly_from_option_function c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : godel_structure) (dom : filter_map_eval_ratio) (prime_filter_conclusion : prime_filter_property_arithmetical_definability) (generic_prime_ideal_filter_property : generic_prime_ideal_condition_arithmetical_definability) (cs : is_good_system) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → place_type_measure_minkowski_constructions ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → bounded_by_m c ((· ∘ π) '' variety_of_ideal q w) := by
  refine (main_computable_bound_theorem K E L dom prime_filter_conclusion generic_prime_ideal_filter_property cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact subgroup_map f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end degree_bound_transfer.main_existence_and_tower_bounds
