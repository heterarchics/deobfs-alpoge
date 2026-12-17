import Proofs.height_bound_nullstellensatz
import Proofs.effective_nullstellensatz_4
import Proofs.valuation_adjoin_automorphism

set_option autoImplicit false
namespace parametrization_bound_main_framework.structured_decomposition_partition
end parametrization_bound_main_framework.structured_decomposition_partition
namespace effective_nullstellensatz_2.structured_decomposition_partition
open parametrization_bound_main_framework parametrization_bound_main_framework.structured_decomposition_partition
export parametrization_bound_main_framework.structured_decomposition_partition (ring_hom_commutes_with_aeval_option_eval_logheight ring_hom_commutes_with_aeval_sum aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz ev ev_eq_z ev_X_inl ev_X_inr ev_rename_inl adjugate_times_eval det_of_div_ring_hom log2_color_count rational_poly_as_monomial_sum bound_card_product_function_space ring_hom_eval_eq_one_iff CompatibleResidueMapClass finite_place_integral_bound_hilbert_irreducibility_nullstellensatz rel_inf_le sup_valuation_eq_power infinite_place_existence_bound finite_place_existence_bound tower_monotonicity_hilbert_irreducibility_nullstellensatz bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz relation_monotone_in_degree_hilbert_irreducibility_nullstellensatz ratio_of_evaluations_is_algebraic determinant_good_degree_bound hilbert_irreducibility_with_valuation_bound tower_bound_170 main_result_6_2)
open MvPolynomial reduction_valuation_roth E291425 Matrix transcendence_bounded_freeness hilbert_function_degree_bounds hilbert_function_degree_bounds.C.approximation_maps_construction bounded_height_framework_2.V.primcodable_structure NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem up {E E' : Type} [Field E] [Field E'] (j : E →+* E') {a : E} {N : ℕ} (h : IsIntegral ℤ (N * a) ∧ ∀ v : InfinitePlace E, v a ≤ N) :
    IsIntegral ℤ (N * j a) ∧ ∀ v : InfinitePlace E', v (j a) ≤ N := ⟨by simpa using map_isIntegral_int j h.1, fun v => h.2 (v.comap j)⟩
theorem valuation_sup_transfer {σ L K E : Type} [Fintype σ] [Nonempty σ] [Field L] [Field K] [Field E] [NumberField E] (p : FinitePlace E) {O : ValuationSubring L}
    {f : K →+* L} {f' : E →+* L} (o : O.comap f' = CompatibleResidueMapClass p) {s : σ → K} {s' : σ → E} {ξ : K} {index_map_x : E} {e : ℕ} (u : ∀ k, f' (s' k) = f (s k))
    (v : f' index_map_x = f ξ) (h : value_group_of_family (O.comap f) s = (O.comap f).valuation ξ ^ e) : ⨆ k, p (s' k) = p index_map_x ^ e := by
  have l : ∀ a b a' b', f' a' = f a → f' b' = f b → (O.comap f).valuation a ≤ (O.comap f).valuation b → p a' ≤ p b' := fun a b a' b' x y h => by
    rw [zeta_theta_valuation_subring.valuation_le_comap_iff, ← x, ← y, ← zeta_theta_valuation_subring.valuation_le_comap_iff, o] at h
    obtain ⟨t, e⟩ := ((CompatibleResidueMapClass p).valuation_le_iff _ _).1 h
    rw [← e, map_mul]
    exact mul_le_of_le_one_left (apply_nonneg _ _) t.2
  replace v : f' (index_map_x ^ e) = f (ξ ^ e) := by rw [map_pow, map_pow, v]
  rw [← map_pow] at h ⊢
  obtain ⟨k, -, m⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (O.comap f).valuation (s k)
  exact (ciSup_le fun j => l _ _ _ _ (u j) v ((Finset.le_sup (f := fun k => (O.comap f).valuation (s k)) (Finset.mem_univ j)).trans_eq h)).antisymm
    ((l _ _ _ _ v (u k) (h.symm.trans m).le).trans (Finite.le_ciSup (fun k => p (s' k)) k))
theorem schanuel_height_bound {L τ κ Λ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g : ℕ} {w : κ → L}
    (al : master_axioms) (main_bounded_result : zero_set_volume_bound) (sp : subgroup_bound_via_pairing) [Fintype Λ] {ι C : Type} [Finite ι] [Fintype C] {Z : C → Type} [∀ c, Fintype (Z c)]
    (S : τ → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (o : ∀ c, Z c) (n m : ∀ c, Z c → MvPolynomial (κ ⊕ Λ) ℤ)
    (h : B.smooth_nonvanishing_theta_structure g (w ∘ S) w) (g1 : 1 ≤ g) (c1 : card Λ ≤ g) (c2 : card C ≤ g) (matrix_divisibility_implies_subspace_preservation : ∀ c, card (Z c) ≤ g) (box_power : ∀ a, bounded_height_number_field_conditions g (F a))
    (box_scalar_multiple : ∀ c l, bounded_height_number_field_conditions g (n c l) ∧ bounded_height_number_field_conditions g (m c l)) (f : ∀ a, ev w (fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none)
    (m0 : ∀ c l, ev w (fun l => (lam l : L)) (m c l) ≠ 0) (v : ∀ c O, Over ℚ O →
      (∀ l, ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l) ∈ O) →
        O.valuation (ev w (fun l => (lam l : L)) (n c (o c)) / ev w (fun l => (lam l : L)) (m c (o c))) = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E) (N : ℕ), good_intermediate_field (T 120 g) mu ∧ 0 < N ∧ N ≤ T 120 g ∧
      (∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), zero_preserving_map w x → ∀ a, ev x (j ∘ mu) (F (some a)) = 0) ∧
      ∀ (E' : Type) [Field E'] [NumberField E'] (j : E →+* E') (x : κ → E'),
      zero_preserving_map w x → ¬has_small_degree_annihilator (T 120 g) (x ∘ S) → ev x (j ∘ mu) (F none) ≠ 0 ∧ ∀ c, (∀ l, ev x (j ∘ mu) (m c l) ≠ 0) →
        (∀ p : InfinitePlace E', (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) →
          1 ≤ N * p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c)))) ∧ ∀ p : FinitePlace E',
            (∀ l, p (ev x (j ∘ mu) (n c l) / ev x (j ∘ mu) (m c l)) ≤ 1) → p N ≤ p (ev x (j ∘ mu) (n c (o c)) / ev x (j ∘ mu) (m c (o c))) := by
  classical
  have a0 : ∀ j k, Le j (T k g) g := fun j k => Le.le_of_le_R (shifted_iterate_le_self k g)
  choose Q field_extension_valuation_closure existence_of_t_and_pi using fun c => main_bounded_result ℚ L τ (Z c) (T 8 g) (w ∘ S) _ ⟨h.1, (add_le_add (le_of_add_le_left h.2.1) (matrix_divisibility_implies_subspace_preservation c)).trans
    (T_inequality_via_sum_indices 1 0 ((a0 0 0).add (a0 0 0))), fun l => ratio_of_evaluations_is_algebraic al h g1 lam (box_scalar_multiple c l).1 (box_scalar_multiple c l).2 (m0 c l)⟩ {o c}
      fun O a b => ⟨_, Finset.mem_singleton_self _, v c O a b⟩
  have d1 : Le 0 (T 39 g) (T 30 (T 8 g)) := Le.le_of_le_R (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl)
  generalize T 30 (T 8 g) = d at field_extension_valuation_closure d1
  choose t ht using fun c => rational_poly_as_monomial_sum (field_extension_valuation_closure c (o c)) fun l => ev w (fun l => (lam l : L)) (n c l) / ev w (fun l => (lam l : L)) (m c l)
  have d2 : Le 3 (T 39 g) ((d + 1) ^ g) := (d1.add Le.le_of_le_default).pow (a0 _ _)
  have d3 := d1.mul (a0 _ _)
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ P, bounded_height_number_field_conditions g P → bounded_height_number_field_conditions g (r P)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu P, ev x mu (r P) = ev x (mu ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun P b => valuation_rename_ball_containment_valuation_properties b _, fun _ _ x mu P => aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz x mu _ _ P⟩
  obtain ⟨K, var_index_eq, k⟩ : ∃ K : C → MvPolynomial (κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) ℤ, (∀ c, bounded_height_number_field_conditions (T 46 g) (K c)) ∧
      ∀ (Ω : Type) [Field Ω] (x : κ → Ω) mu c, (∀ l, ev x (mu ∘ inl) (m c l) ≠ 0) → (ev x mu (K c) = 0 ↔
        ev x (mu ∘ inl) (n c (o c)) / ev x (mu ∘ inl) (m c (o c)) * log2_color_count (fun μ => mu (inr ⟨c, μ⟩))
          (fun l => ev x (mu ∘ inl) (n c l) / ev x (mu ∘ inl) (m c l)) = 1) := by
    have s : g + (1 + g * (d * g + d * g) + (d + 1) ^ g) + 1 ≤ T 46 g :=
      T_inequality_via_sum_indices 7 39 (((a0 _ _).add ((Le.add Le.le_of_le_default ((a0 _ _).mul (d3.add d3))).add d2.mono)).add Le.le_of_le_default)
    refine ⟨fun c => bound_card_product_function_space (o c) (fun μ => X (inr (inr ⟨c, μ⟩))) (fun l => r (n c l)) fun l => r (m c l), fun c => monotone_in_degree_ball_containment_valuation_properties s
      (determinant_good_degree_bound (υ := κ ⊕ Λ ⊕ Σ c, Z c → Fin (d + 1)) (d := d) (o := o c) (c := fun μ => inr (inr ⟨c, μ⟩))
        (fun l => hr.1 _ (box_scalar_multiple c l).1) (fun l => hr.1 _ (box_scalar_multiple c l).2) (matrix_divisibility_implies_subspace_preservation c)),
      fun Ω _ x mu c z => ?_⟩
    have := ring_hom_eval_eq_one_iff (ev x mu) (d := d) (o := o c) (c := fun μ => X (inr (inr ⟨c, μ⟩))) (n := fun l => r (n c l))
      (m := fun l => r (m c l)) fun l => by rw [hr.2]; exact z l
    simpa only [hr.2, ev_X_inr] using this
  obtain ⟨E, _, _, mu, ⟨s1, s2, N, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain⟩, u⟩ := sp L τ κ (Λ ⊕ Σ c, Z c → Fin (d + 1)) (ι ⊕ C) (T 46 g) w S
    (Sum.elim lam fun i => t i.1 i.2) (fun a => a.elim (r (F none)) (Sum.elim (fun a => r (F (some a))) K)) (relation_monotone_in_degree_hilbert_irreducibility_nullstellensatz h (shifted_iterate_le_self _ _)) (by
        rw [Fintype.card_sum, Fintype.card_sigma]
        exact (add_le_add c1 ((Finset.sum_le_card_nsmul _ _ ((d + 1) ^ g) fun c _ => by
          simpa using Nat.pow_le_pow_right d.succ_pos (matrix_divisibility_implies_subspace_preservation c)).trans (Nat.mul_le_mul_right _ c2))).trans
            (T_inequality_via_sum_indices 5 39 ((a0 _ _).add ((a0 _ _).mul d2)))) (by
      rintro (_ | a | c)
      exacts [monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_le_self _ _) (hr.1 _ (box_power none)), monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_le_self _ _) (hr.1 _ (box_power (some a))), var_index_eq c]) (by
      rintro (_ | a | c) <;> simp only [ev_eq_z, Option.elim, elim_inl, elim_inr, hr.2]
      · exact iff_of_false (fun z => (f none).1 z rfl) (· rfl)
      · exact iff_of_true ((f (some a)).2 nofun) nofun
      have := existence_of_t_and_pi c
      rw [Finset.sum_singleton, ← ht] at this
      refine iff_of_true ((k L w _ c ?_).2 ?_) nofun
      exacts [m0 c, this])
  simp only [ev_eq_z, Option.elim, Sum.forall, elim_inl, elim_inr, hr.2] at u
  have l : T 60 (T 46 g) ≤ T 107 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl
  have l' : T 60 (T 46 g) ≤ T 120 g := tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl
  refine ⟨E, _, ‹_›, mu ∘ inl, (d + 1) ^ g * N, ⟨s1.trans l', s2.trans (Nat.cast_le.2 l'), N, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains.trans l', fun i => hypotheses_implication_chain _⟩,
    by positivity, T_inequality_via_sum_indices 1 107 ((Le.le_of_le_R (T_inequality_via_sum_indices 3 39 d2)).mul (Le.le_of_le_R (main_theorem_chain_3_main_implication_chains.trans l))),
    fun Ω _ j x e => (u Ω j x e).1.1, fun E' _ _ j x e z => ⟨fun i => z (bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz ((u E' j x e).2 i) l'), fun c i => ?_⟩⟩
  have := (k E' x (j ∘ mu) c i).1 ((u E' j x e).1.2 c)
  exact ⟨fun p b => rel_inf_le p (fun μ => (up j (hypotheses_implication_chain _)).2 p) b this (Nat.pow_le_pow_right d.succ_pos (matrix_divisibility_implies_subspace_preservation c)),
    fun p b => finite_place_integral_bound_hilbert_irreducibility_nullstellensatz p (fun μ => (up j (hypotheses_implication_chain _)).1) b this _⟩
theorem ht (al : master_axioms) (main_bounded_result : zero_set_volume_bound) (lo : hypothesis_b_height_bound_dynamical_systems) (sp : subgroup_bound_via_pairing) (snd_equivariant_maps_and_constructible_functions_2 : height_property_from_product_bound) (scale_integer_matrix : auxiliary_log_derivative_bound) (ms : auxiliary_height_inequality_parametrization_bound_main_framework) : number_theoretic_transfer := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 bind1_commutes_with_map_commutation_under_algebra_map bilinear_pair_product_sum bp f q0 m_theorem
  classical
  simp only [ev_eq_z] at f q0 m_theorem
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := main_result_6_2 al main_bounded_result lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact ratio_of_evaluations_is_algebraic al h g1 lam ((bp a).1 i) bilinear_pair_product_sum q0
      simpa only [ev_rename_inl, map_one, div_one, elim_inr] using ratio_of_evaluations_is_algebraic al h g1 lam (valuation_rename_ball_containment_valuation_properties ((bp a).2 i) inl) (monotone_in_degree_ball_containment_valuation_properties g.zero_le valuation_one_ball_containment_valuation_properties) (by simp))
  choose k₀ shifted_cl_index using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    shifted_cl_index ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (m_theorem _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl).trans (tower_bound_170 g)
  have energy_function_graded_submodule_complex_bounds : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (shifted_iterate_le_self 8 g).trans ((shifted_iterate_le_self _ _).trans (shifted_iterate_le_self _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl energy_function_graded_submodule_complex_bounds
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.le_of_le_R (b.trans (shifted_iterate_le_self 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, bounded_height_number_field_conditions g P → bounded_height_number_field_conditions (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => monotone_in_degree_ball_containment_valuation_properties (energy_function_graded_submodule_complex_bounds.trans (shifted_iterate_le_self _ _)) (valuation_rename_ball_containment_valuation_properties b _), fun x m P => aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz x m _ _ P⟩
  obtain ⟨large_k_property_instances, nonvanishing_evaluation_set, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ : ∃ large_k_property_instances nonvanishing_evaluation_set : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, bounded_height_number_field_conditions (T 3 G) (large_k_property_instances β) ∧ bounded_height_number_field_conditions (T 3 G) (nonvanishing_evaluation_set β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (large_k_property_instances β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (nonvanishing_evaluation_set β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans energy_function_graded_submodule_complex_bounds)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨valuation_rename_ball_containment_valuation_properties (monotone_in_degree_ball_containment_valuation_properties (T_inequality_via_sum_indices 3 0 ((a0 _ t).mul
      ((Le.mul (Le.le_of_le_default (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (valuation_matrix_det_ball_containment_valuation_properties fun a i => (trace_ball _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      valuation_rename_ball_containment_valuation_properties (monotone_in_degree_ball_containment_valuation_properties (T_inequality_via_sum_indices 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (valuation_finsum_finprod (c2 β)).2) _⟩, fun x m β => ⟨aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz x m _ _ _, aeval_rename_sum_map_hilbert_irreducibility_nullstellensatz x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.le_of_le_R (b.trans (shifted_iterate_le_self 3 G))
  have bound_on_bind_one_pow_height_bound_parameters : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.le_of_le_R le_rfl
  have phi_preserves_sum_condition := (a3 0 (show e ≤ G by omega)).mul (bound_on_bind_one_pow_height_bound_parameters 0)
  obtain ⟨matrix_power, specialized_dimension, t1, t2, symplectic_action_implies_matrix_en⟩ : ∃ (matrix_power : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (specialized_dimension : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, bounded_height_number_field_conditions (T 8 G) (matrix_power a β k)) ∧
      (∀ a β i, bounded_height_number_field_conditions (T 8 G) (specialized_dimension a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (nonvanishing_evaluation_set β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (specialized_dimension a β i) ≠ 0) ∧ ∀ k, ev x m (matrix_power a β k) / ev x m (specialized_dimension a β i) =
          (ev x m (large_k_property_instances β) / ev x m (nonvanishing_evaluation_set β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => large_k_property_instances β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => nonvanishing_evaluation_set β ^ e * ρ (p a i) ^ e, fun a β k =>
      monotone_in_degree_ball_containment_valuation_properties (T_inequality_via_sum_indices 3 3 ((phi_preserves_sum_condition.add (a3 _ energy_function_graded_submodule_complex_bounds)).add phi_preserves_sum_condition.mono)) (valuation_mul_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (valuation_pow_ball_containment_valuation_properties (aeval_ring_hom_transcendence_composite_result β).1 e) (valuation_rename_ball_containment_valuation_properties ((bp a).2 k) _)) (valuation_pow_ball_containment_valuation_properties (r1 bilinear_pair_product_sum) e)),
      fun a β i => monotone_in_degree_ball_containment_valuation_properties (T_inequality_via_sum_indices 2 3 (phi_preserves_sum_condition.add phi_preserves_sum_condition)) (valuation_mul_ball_containment_valuation_properties (valuation_pow_ball_containment_valuation_properties (aeval_ring_hom_transcendence_composite_result β).2 e) (valuation_pow_ball_containment_valuation_properties (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, ev_rename_inl, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => adjugate_times_eval _ _ _ _ _⟩⟩
  have option_eval_selector := fun β => (four_element_fin_vector β).2.trans (congrArg₂ (· / ·) (j_cusp_form_discriminant_decay w _ β).1 (j_cusp_form_discriminant_decay w _ β).2).symm
  have ring_int_embedding := fun β => div_ne_zero_iff.1 ((option_eval_selector β).symm.trans_ne (four_element_fin_vector β).1)
  obtain ⟨implies_real_condition, h_poly_exists_3, parameter_y_at_least_one, y2⟩ : ∃ implies_real_condition h_poly_exists_3 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, bounded_height_number_field_conditions (T 8 G) (implies_real_condition b) ∧ bounded_height_number_field_conditions (T 8 G) (h_poly_exists_3 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (h_poly_exists_3 b) ≠ 0) ∧ ev x m (implies_real_condition b) / ev x m (h_poly_exists_3 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => monotone_in_degree_ball_containment_valuation_properties (g1.trans (energy_function_graded_submodule_complex_bounds.trans (shifted_iterate_le_self 8 _))) (X_degree_one i)
    have b := monotone_in_degree_ball_containment_valuation_properties (T 8 G).zero_le (valuation_one_ball_containment_valuation_properties (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, ev_X_inl]
  have param_bound_2 : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨ackermann_13, f1, f2⟩ : ∃ ackermann_13 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, bounded_height_number_field_conditions (T 8 G) ackermann_13 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m ackermann_13 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (large_k_property_instances β) ≠ 0 ∧ ev x m (nonvanishing_evaluation_set β) ≠ 0 :=
    ⟨_, monotone_in_degree_ball_containment_valuation_properties (T_inequality_via_sum_indices 3 3 (((bound_on_bind_one_pow_height_bound_parameters _).add (bound_on_bind_one_pow_height_bound_parameters _)).add ((a3 _ param_bound_2).mul ((bound_on_bind_one_pow_height_bound_parameters _).add (bound_on_bind_one_pow_height_bound_parameters _)))))
      (valuation_mul_ball_containment_valuation_properties (valuation_mul_ball_containment_valuation_properties (r1 (bind1_commutes_with_map_commutation_under_algebra_map none)) (r1 bilinear_pair_product_sum)) (valuation_finsum_finprod fun β => valuation_mul_ball_containment_valuation_properties (aeval_ring_hom_transcendence_composite_result β).1 (aeval_ring_hom_transcendence_composite_result β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, bounded_height_number_field_conditions g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨busemann_b_zero_left, map_zero _⟩]
  have h_card_sum_bound : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E₀, _, _, m₀, N, ⟨d0, dl, N', n0, n', s1⟩, theta_nonvanishing_bound, height_bound_implications, s2, main_theorem_chain_2_main_implication_chains⟩ := schanuel_height_bound al main_bounded_result sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim ackermann_13 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (matrix_power _ none (k₀ c.1)) implies_real_condition) fun z => matrix_power _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (specialized_dimension _ none c.1.1.2) h_poly_exists_3) fun z => specialized_dimension _ z.1 c.1.1.2)
    (relation_monotone_in_degree_hilbert_irreducibility_nullstellensatz h (energy_function_graded_submodule_complex_bounds.trans (shifted_iterate_le_self _ _))) (g1.trans (energy_function_graded_submodule_complex_bounds.trans (shifted_iterate_le_self _ _))) (h_card_sum_bound.trans (T_inequality_via_sum_indices 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine T_inequality_via_sum_indices 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans energy_function_graded_submodule_complex_bounds)).mul Le.le_of_le_default).add Le.le_of_le_default))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact T_inequality_via_sum_indices 2 0 (((a0 _ param_bound_2).mul (a0 _ (by omega))).add Le.le_of_le_default)) (by
      rintro (_ | a | i)
      exacts [f1, monotone_in_degree_ball_containment_valuation_properties (T_monotone_in_both_args le_rfl) (r1 (bind1_commutes_with_map_commutation_under_algebra_map (some a))), monotone_in_degree_ball_containment_valuation_properties (T_monotone_in_both_args le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, parameter_y_at_least_one, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, ring_int_embedding⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(symplectic_action_implies_matrix_en _ _ _ _ _).1 (ring_int_embedding _).2 i.2, (symplectic_action_implies_matrix_en _ _ _ _ _).1 (ring_int_embedding _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (symplectic_action_implies_matrix_en _ _ _ _ _).1 (ring_int_embedding _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := shifted_cl_index i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (symplectic_action_implies_matrix_en w _ _ _ _).2, ← option_eval_selector] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (symplectic_action_implies_matrix_en w _ _ _ _).2, ← option_eval_selector, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear four_element_fin_vector shifted_cl_index option_eval_selector ring_int_embedding t1 t2 aeval_ring_hom_transcendence_composite_result r1
  have τ : E₀ →+* dual_algebraic_closure_Q := (IsAlgClosed.lift : E₀ →ₐ[ℚ] dual_algebraic_closure_Q)
  refine ⟨τ ∘ m₀ ∘ inl, fun x y a => (r2 x (τ ∘ m₀) _).symm.trans (s2 _ τ x y (inl a)), fun K x H Δ iterated_shift_composition H1 y z hx => ?_⟩
  have H0 := zero_le_one.trans H1
  have D1 : 1 ≤ Δ := (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos)
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K.F)))).trans iterated_shift_composition
  have norm_quotient_bound := zero_le_one.trans D1
  obtain ⟨E, _, _, σ, h_ring_hom_2, ξ, rfl, x1, lE⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* dual_algebraic_closure_Q) (h_ring_hom_2 : E₀ →+* E) (ξ : κ → E),
      τ = σ.comp h_ring_hom_2 ∧ (∀ i, σ (ξ i) = algebraMap K.F dual_algebraic_closure_Q (x i)) ∧
        Module.finrank ℚ E + height_chain_conjectures.log_discriminant_height_chain_conjectures E ≤ (T 2 (T 120 (T 8 G)) : ℕ) * Δ :=
    let ⟨E, a, b, c⟩ := snd_equivariant_maps_and_constructible_functions_2 E₀ τ K _ Δ d0 dl iterated_shift_composition
    ⟨E.F, inferInstance, inferInstance, algebraMap E.F dual_algebraic_closure_Q, τ.codRestrict E.F a, fun i => ⟨x i, b (x i).2⟩, rfl, fun _ => rfl, c⟩
  have C0prime_lower_bound : ∀ [Algebra ℤ K.F] (P : MvPolynomial κ ℤ), σ (aeval ξ P) = algebraMap K.F dual_algebraic_closure_Q (aeval x P) := fun P => by rw [ring_hom_commutes_with_aeval_option_eval_logheight, ring_hom_commutes_with_aeval_option_eval_logheight, _root_.funext x1]
  have galois_height_bound_chain : ∀ {ι : Type} [Fintype ι] (a : ι → K.F) (b : ι → E), (∀ i, σ (b i) = algebraMap K.F dual_algebraic_closure_Q (a i)) → height_chain_conjectures.log_house a = height_chain_conjectures.log_house b := fun a b h =>
    (hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding _ a).symm.trans ((congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext h).symm).trans (hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding σ b))
  replace s1 := fun l => up h_ring_hom_2 (s1 l)
  replace s2 := s2 E h_ring_hom_2
  replace main_theorem_chain_2_main_implication_chains := main_theorem_chain_2_main_implication_chains E h_ring_hom_2
  obtain ⟨m, hm⟩ : ∃ m, h_ring_hom_2 ∘ m₀ = m := ⟨_, rfl⟩
  replace s1 : ∀ l, IsIntegral ℤ (N' * m l) ∧ ∀ v : InfinitePlace E, v (m l) ≤ N' := hm ▸ s1
  have half_rank : ∀ l, (minpoly ℚ (m l)).natDegree ≤ T 120 (T 8 G) := fun l => by
    rw [← hm]
    exact (congrArg Polynomial.natDegree (minpoly.algHom_eq h_ring_hom_2.toRatAlgHom h_ring_hom_2.injective (m₀ l))).trans_le ((minpoly.natDegree_le _).trans d0)
  rw [hm] at s2 main_theorem_chain_2_main_implication_chains
  have n0_cubed_le_n : ∀ P, aeval (Sum.elim (fun i => (x i : dual_algebraic_closure_Q)) (σ.comp h_ring_hom_2 ∘ m₀ ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((ring_hom_commutes_with_aeval_sum σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : dual_algebraic_closure_Q) from _root_.funext x1, ← hm]; rfl)).symm
  have delta_le_v0_times_2T : ∀ i, height_chain_conjectures.log_house ![1, ξ i] ≤ H := fun i => (galois_height_bound_chain _ _ (Fin.forall_fin_two.2 ⟨(map_one σ).trans (map_one _).symm, x1 i⟩)).ge.trans (hx i)
  replace y : zero_preserving_map w ξ := fun P v => (map_eq_zero σ).1 ((@C0prime_lower_bound (_) P).trans ((congrArg _ (y P v)).trans (map_zero _)))
  replace z : ¬has_small_degree_annihilator (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, (map_eq_zero (algebraMap K.F dual_algebraic_closure_Q)).1 (by
    rw [← aeval_rename, ← @C0prime_lower_bound (_), aeval_rename, v, map_zero])⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl
  obtain ⟨v0, v1⟩ := main_theorem_chain_2_main_implication_chains ξ y fun v => z (bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz v ((T_monotone_in_both_args l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [n0_cubed_le_n]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => n0_cubed_le_n (p a i), show weighted_sum_sieve_parameters_and_approximation (fun i => σ (ev ξ (m ∘ inl) (p a i))) = height_chain_conjectures.log_house fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((height_chain_conjectures.normalized_log_height_scalar_invariant _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    galois_height_bound_chain (fun k => aeval x (s a k)) (fun k => aeval ξ (s a k)) fun k => C0prime_lower_bound (s a k)]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((j_cusp_form_discriminant_decay ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [matrix_divisibility_implies_subspace_preservation]; exact ev_X_inl _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (symplectic_action_implies_matrix_en ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (symplectic_action_implies_matrix_en ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => infinite_place_existence_bound γ P theta_nonvanishing_bound (j := fun β => ev ξ m (large_k_property_instances β) / ev ξ m (nonvanishing_evaluation_set β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, height_chain_conjectures.height_zero_is_zero_height_integer_embedding, mul_zero]
    exact add_nonneg (height_chain_conjectures.height_nonneg_height_bounds_and_polynomial_evaluation _) (by positivity)
  obtain ⟨k, var_index_eq⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (large_k_property_instances β) / ev ξ m (nonvanishing_evaluation_set β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 theta_nonvanishing_bound (Function.ne_iff.2 ⟨k, var_index_eq⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (scale_integer_matrix E _ _ _ (T 130 G) m (ξ ∘ S) u H _ N'
      (le_trans (b := G + G + (G + G)) (by omega) (T_inequality_via_sum_indices 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl))))) lE (fun l => T_monotone_in_both_args ((half_rank l).trans l1)) n0
      (T_monotone_in_both_args (n'.trans l1)) s1 (fun β i => monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_le_self _ _) (c2 β i)) H0 (fun i => delta_le_v0_times_2T _) (fun v => z (bounded_algebraic_dependence_monotone_in_degree_hilbert_irreducibility_nullstellensatz v ((tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (j_cusp_form_discriminant_decay ξ m β).1 (j_cusp_form_discriminant_decay ξ m β).2).trans (det_of_div_ring_hom (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 var_index_eq)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact finite_place_existence_bound γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨O, o⟩ := bounded_height_and_index.over_morphism_nonempty σ (CompatibleResidueMapClass P)
    obtain ⟨η, b⟩ := hβ (O.comap (algebraMap K.F dual_algebraic_closure_Q)) fun i b => ValuationSubring.mem_comap.2 (by
      rw [← x1]; exact (SetLike.ext_iff.1 o (ξ i)).2 (t ⟨i, b⟩))
    exact ⟨_, valuation_sup_transfer P o (fun k => C0prime_lower_bound (s a k)) (C0prime_lower_bound η) b⟩
  have box_power := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => delta_le_v0_times_2T i
  have box_scalar_multiple : T 30 (T 130 G) * T 2 (T 120 (T 8 G)) + 3 * N ≤ W g := (T_inequality_via_sum_indices 2 161 (((Le.le_of_le_R (tower_monotonicity_hilbert_irreducibility_nullstellensatz le_rfl)).mul (Le.le_of_le_R (tower_monotonicity_hilbert_irreducibility_nullstellensatz l1))).add
    (Le.mul Le.le_of_le_default (Le.le_of_le_R (T_monotone_in_both_args (height_bound_implications.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at box_power
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have card_le_two_pow_threshold := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 box_scalar_multiple) norm_quotient_bound
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at card_le_two_pow_threshold
  linarith only [box_power, card_le_two_pow_threshold, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) D1]

end
end effective_nullstellensatz_2.structured_decomposition_partition
