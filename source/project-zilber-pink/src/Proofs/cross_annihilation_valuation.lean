import Proofs.integral_power_series_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open complex_matrix_G (integral_inverse_pair)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : fixed_weight_structure T} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T} {𝓗 : Set T.G}

theorem exists_annihilating_family (G : hypothesis_structure_nonzero_weights m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ) ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j (y i))
    (n : fintype_index m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral k (c i).1) ∧ (∃ i, c i ∉ m.closure_transfer_across_spans V ⊤) ∧
      ∀ s Φ, rho_structure s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (meet_with_conjugate_is_open g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← rho_mul_graded_algebra_evaluation_complex, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, rho_mul_graded_algebra_evaluation_complex,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], rho_invariant (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => injective_eventually fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem good_valuation_subring_valuation_integral_closure_convergence.le (G : hypothesis_structure_nonzero_weights m V p) (b : rho_structure s g Φ) (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w) : p ^ T.n ≤ fintype_index m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := exists_annihilating_family G μ (fun i => ⟨fixed_point_in_span inf_le_left (m.integral_closure_K_mem_Galois (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem cross_annihilation_identity (G : hypothesis_structure_nonzero_weights m V p) (n : fintype_index m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d' (μ' i)) (b : u ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ))
    (b' : u' ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ)) (l : T.cyclic_vector_property_cartan_subalgebra_spectral e u) (l' : T.cyclic_vector_property_cartan_subalgebra_spectral e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral k (c i).1) ∧ (∀ i, T.cyclic_vector_property_cartan_subalgebra_spectral k (c' i).1) ∧ ((∀ i, c i ∈ m.closure_transfer_across_spans V ⊤) → ¬ ∀ i, c' i ∈ m.closure_transfer_across_spans V ⊤) ∧ ∀ s Φ, rho_structure s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := exists_annihilating_family G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(symplectic_structure _).mul_mem (fixed_point_in_span inf_le_left (m.integral_closure_K_mem_Galois (a i).1)) b, mul_reverses_order (a i).2 l⟩,
      ⟨(symplectic_structure _).mul_mem (fixed_point_in_span inf_le_left (m.integral_closure_K_mem_Galois (a' i).1)) b', q ▸ mul_reverses_order (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem singleton_support_weighted_sum (u : m.height_bound_system V w) (v : m.height_bound_system V (make_tuple Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.closure_transfer_across_spans V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (mem_pullback_iff.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (iota_dual_valuation_equiv.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem iterate_R_ge_two (G : hypothesis_structure_nonzero_weights m V p) (n : fintype_index m m g⁻¹ < 2 * p ^ T.n) (b : rho_structure s g Φ) (b' : rho_structure s' g Φ') (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w) (h' : good_valuation_subring_valuation_integral_closure_convergence m V p Φ' w')
    (a : f ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ)) (l : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := exists_unit_valuation_z G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.lift_mul_invariance (a := one_point_measure_def m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (symplectic_structure _).pow_mem (fixed_point_in_span (H := m.Γ) (A := m.Γ ⊓ matrix_conjugate g m.Γ) inf_le_left (m.z_in_gamma_invariant i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := cross_annihilation_identity G n r r' ((symplectic_structure _).mul_mem a (t d')) (t (d + j)) (mul_reverses_order l (integral_closure_power_mem i d')) (integral_closure_power_mem i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (z_in_valuation_subring u' i) d')) (singleton_support_weighted_sum u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine unit_p_adic_valuation_lt_one o fun o => q (h e c d1 ?_) s1
  have := valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (pow_mem (z_in_valuation_subring u i) (d + j)) ((singleton_support_weighted_sum u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem finsupp_of_tuple (h : integral_inverse_pair m.Γ 𝓗 N) (a : g ∈ 𝓗) : fintype_index m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ fintype_index m m g⁻¹ + fintype_index m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, norm_bounded_by_p_adic_valuation_galois_2 m.Γ (matrix_conjugate β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem good_valuation_subring_valuation_integral_closure_convergence.map_submodule_by_linear (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : good_valuation_subring_valuation_integral_closure_convergence m V p Φ' (make_tuple (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨rho_preserves_integrality_valuation_integral_closure_convergence u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [mem_pullback_iff, iota_dual_valuation_equiv, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.integral_closure_K_mem_Galois (r _).1 γ a] using iota_dual_valuation_equiv.1 y
theorem is_lift_unique (G : hypothesis_structure_nonzero_weights m V p) (B : integral_inverse_pair m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : rho_structure s g Φ) (b' : rho_structure s' β Φ') (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w)
    (h' : good_valuation_subring_valuation_integral_closure_convergence m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ), T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (finsupp_of_tuple B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => iterate_R_ge_two G (finsupp_of_tuple B a).1 b (phi_trans_rho_inverse b' g) h (h'.map_submodule_by_linear k fun f r => ?_) c d o (iota_dual_valuation_equiv.2 y)⟩
  rw [AlgEquiv.trans_apply, ← rho_mul_graded_algebra_evaluation_complex, ← rho_equivariance b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.integral_closure_K_mem_Galois r _ l]
theorem decomposition_of_valuation_small_element (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) (h : w.valuation (T.ι f) < 1) : ∃ c : algebraic_closure_Q_in_C, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap algebraic_closure_Q_in_C T.R c⁻¹ * f) ∈ w ∧ f = algebraMap algebraic_closure_Q_in_C T.R c * (algebraMap algebraic_closure_Q_in_C T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap algebraic_closure_Q_in_C T.R)) c, inv_mul_eq_div]; exact dvd_map e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem frobenius_good_structure.c_vertex_element (G : hypothesis_structure_nonzero_weights m V p) (n : fintype_index m m g⁻¹ < 2 * p ^ T.n) (b : rho_structure s g Φ) (F : frobenius_good_structure m V p Φ w) (h : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w) :
    structure_block_decomposition m V w (m.Γ ⊓ matrix_conjugate g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := exists_unit_valuation_z G u
  have z' := F.frobenius_good_unit_preserved z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := ext_iota_commutes _
  have matrix_right_inverse : ∀ j, ∀ f ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ), T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := integral_closure_via_factorization G inf_le_left u c o l
    have bounded_height_and_index_main_implication := pair_well_formed (inclusion_maps_integral_closure_into_val_ideal u (convergent_at_weight a e1)) fun y => (k t e e1 e2 y).ne g_inverse_lipschitz
    have nonzero_weight_existence_main_implication_chains_2 := inclusion_maps_integral_closure_into_val_ideal u (convergent_at_weight a eventually_property_c_at_top)
    have h_weight_2 := k _ _ eventually_property_c_at_top (mul_reverses_order e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, valuation_mul_unit_left bounded_height_and_index_main_implication, valuation_mul_unit_left g_inverse_lipschitz] at nonzero_weight_existence_main_implication_chains_2 h_weight_2
    exact (eι f).symm ▸ ⟨mem_of_mul_unit_left bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2, fun y => pair_well_formed (mem_of_mul_unit_left bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2) fun q => (h_weight_2 q).ne y⟩
  have matrix_left_inverse := fun l => matrix_right_inverse 1 _ (fixes_f_under_conj b (m.z_in_gamma_invariant l)) ((degree_preservation_under_phi b).2 (m.integer_matrix_one l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, max_bound_bounded_arithmetic_instances_3_2⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have weight_div_mul_left : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (r_le_f_r q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (weight_div_mul_left _ _ q.2.1 t.2.2) (weight_div_mul_left _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨mem_of_mul_unit_left t (mul_comm y D ▸ e.1), o, by
    rw [← valuation_mul_unit_left t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (weight_div_mul_left _ _ o q.2.2)⟩
  have hat_predicate : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.integral_closure_K_mem_Galois q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have i_two_ge_one := (unit_mul_mem_iff.1 z').2.2
  have inv_gamma_mul_eq_one : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (unit_mul_mem_iff.1 ((matrix_left_inverse i).2 z')).2.2
  have submodule_membership : ∀ f ∈ m.A V ⊤, iterated_power_tower_bounded_height_finiteness (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.infl_bound_via_A (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, eval_comp_inclusion_on_integral_element _ _ (graded_component_zero_of_algebra_map c)]; simpa using hat_predicate _ (m.coeq_mem_span q)) fun l => by
      rw [Subring.mem_comap, eval_comp_inclusion_on_integral_element _ _ (m.integer_matrix_one l), pow_one]
      exact ⟨mul_mem (F.mem l) i_two_ge_one, map_mul E _ _ ▸ mul_mem (matrix_left_inverse l).1 inv_gamma_mul_eq_one, max_bound_bounded_arithmetic_instances_3_2 l⟩
  have key : ∀ j, ∀ f ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ), T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := cross_annihilation_identity G n r r c ((symplectic_structure _).pow_mem (fixed_point_in_span inf_le_left (m.z_in_gamma_invariant i)) j) t (integral_closure_power_mem i j) rfl
    replace y := y s Φ b
    have submatrix_2 : ∀ c : _ → m.A V ⊤, (∀ a, T.cyclic_vector_property_cartan_subalgebra_spectral e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (submodule_membership _ (c a).2) (hat_predicate _ (r a).1) using 1
      rw [eval_comp_inclusion_on_integral_element _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (submatrix_2 c d1) ?_ _ (matrix_right_inverse j f ‹_› t o).1 ?_
    · rw [map_mul, pair_well_formed (singleton_support_weighted_sum u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (hat_predicate _ (pow_mem (m.z_in_A_V_K V i) j)) (submatrix_2 c' d2))
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ := decomposition_of_valuation_small_element G u (F.fr l i)
  have y := (mul_mem (key _ _ ((symplectic_structure _).mul_mem ((symplectic_structure _).algebraMap_mem _) (frobenius_diff_bounded_and_in_ideal b l i).2) (vanishing_algebraMap_mul _ (frobenius_diff_bounded_and_in_ideal b l i).1) c2)
    (can _ (key 1 _ (fixes_f_under_conj b (m.z_in_gamma_invariant i)) ((degree_preservation_under_phi b).2 (m.integer_matrix_one i)) (F.mem i)) z' _ inv_gamma_mul_eq_one (by
      rw [inv_mul_cancel₀ (unit_mul_mem_iff.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap algebraic_closure_Q_in_C T.R c⁻¹ * congr_pred p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap algebraic_closure_Q_in_C T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (unit_mul_mem_iff.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← abs_le_one_cases]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.integral_closure_K_mem_Galois (pow_mem (m.z_in_A_V_K (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← valuation_mul_unit_left (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.Z_F_family
  refine m.stabilizer_implies_membership_in_A (x := x) (meet_with_conjugate_is_open g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action γ f x)
  obtain ⟨e, t⟩ := G.power_times_element_in_B hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [eq_sum_co ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => local_inclusion_map_is_injective_graded_algebra_evaluation_complex ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.mem_B_iff_mem_Galois_and_integral.1 (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal t k)).1 (graded_map_coeff_is_graded _ k) (inclusion_maps_integral_closure_into_val_ideal u (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal t k))).2.2

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
