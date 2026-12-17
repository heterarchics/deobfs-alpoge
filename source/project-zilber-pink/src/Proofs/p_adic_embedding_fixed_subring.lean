import Proofs.p_adic_galois_fixed_points

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.cyclotomic_galois_valuation
open p_adic_galois_framework Finset geometric_nullstellensatz_condition
variable {p n : ℕ} [Fact p.Prime] {u u' : p_adic_field_data p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem eval2_U_j_scaling (a : is_good_embedding_p_adic_galois_framework u e O) : ∃ J : ℚ_[p] →+* ℂ, (∀ c : ℤ_[p], J c ∈ e.range) ∧ ∀ c, ∃ m : ℕ, (p : ℂ) ^ m * J c ∈ e.range := by
  let z : ℤ_[p] →+* u.W := (u.j.comp PadicInt.Coe.ringHom).codRestrict _ fun c => (u.hW _).2 ⟨(u.hj _).1, (u.hj _).2.trans_le c.2⟩
  have i : Function.Injective (e.comp (PowerSeries.C.comp z)) := fun _ _ y =>
    Subtype.ext (u.j.injective (congrArg Subtype.val (PowerSeries.C_injective (a.inj y))))
  have k : ∀ c : ℤ_[p], IsFractionRing.lift i (c : ℚ_[p]) ∈ e.range := fun c => ⟨_, (IsFractionRing.lift_algebraMap i c).symm⟩
  refine ⟨_, k, fun c => ?_⟩
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖c‖ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  exact ⟨m, by simpa using k ⟨p ^ m * c, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ ((norm_nonneg c).trans_lt l)]; exact l.le⟩⟩
def theta_function_properties_trace_identities_and_valuation_bounds (O : Subring ℂ) {N : ℕ → Subgroup (quadratic_form_bound_span u e t)} (h : Antitone N) : Subring ℂ := growth_bound_structure p O ⊓
  { carrier := {x | ∃ m, ∀ g ∈ N m, g.1 x = x}
    one_mem' := ⟨0, fun _ _ => map_one _⟩
    zero_mem' := ⟨0, fun _ _ => map_zero _⟩
    neg_mem' := fun ⟨m, a⟩ => ⟨m, fun g v => by rw [map_neg, a g v]⟩
    mul_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_mul, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩
    add_mem' := fun ⟨m, a⟩ ⟨m', a'⟩ => ⟨max m m', fun g v => by rw [map_add, a g (h le_sup_left v), a' g (h le_sup_right v)]⟩ }

theorem opaque_implication_instance : long_implication_chain_eight_hypotheses := fun cp shifted_finsupp_construction fr fin_n_vector fiber_norm_scaling p_lifts_to_ring sp i_e_anticommutation p _ u e t O h2 a h n ρ u' s r g1 g2 => by
  classical
  have q_bracket_bound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have q0 := one_pos.trans q_bracket_bound
  obtain ⟨N, analytic, hN⟩ := inductive_step_iterated (⟨⟨fun g => ρ g.1, r.1.1⟩, fun g g' => r.1.2.1 _ g.2.1 _ g'.2.1⟩ : quadratic_form_bound_span u e t →* _) (cast_to_complex u e t)
  have nz : ∀ (m : ℕ) (g : quadratic_form_bound_span u e t), ‖(cast_to_complex u e t g).1 - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) ↔ g.1 (epsilon_M p m) = epsilon_M p m := fun m g => by
    rw [← zmod_pow_zero_iff_norm_bound, map_sub, map_one, sub_eq_zero]; exact cyclotomic_char_trivial_iff_fixed_zeta
  choose b bound_iterated index_three k_leq_R_bound card_le_two_pow_T using fun m : ℕ => @finite_set_invariant_under_galois p n _ u e t O i_e_anticommutation h2 a h ρ r _ (zpow_pos q0 _) (N m) (hN m).1 (hN m).2.1
    fun g v => (((hN m).2.2 g).1 v).1
  obtain ⟨J, galois_sum_bound, s_unit_equation_bound⟩ := eval2_U_j_scaling a
  have shift_odd_indexed_linear_map : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  have growth_subalgebra : ∀ (g : fixed_weight_structure) (m : ℕ) x, g (p ^ m * x) = p ^ m * g x := fun g m x => by rw [map_mul, map_pow, map_natCast]
  have strip_domain_existence : ∀ (g : quadratic_form_bound_span u e t) c, g.1 (J c) = J c := fun g c => let ⟨m, f, y⟩ := s_unit_equation_bound c
    mul_left_cancel₀ (pow_ne_zero m approx_const) (by rw [← growth_subalgebra, ← y, g.2.1])
  letI : Algebra ℚ_[p] (theta_function_properties_trace_identities_and_valuation_bounds O analytic) := (J.codRestrict (theta_function_properties_trace_identities_and_valuation_bounds O analytic) fun c =>
    (⟨(s_unit_equation_bound c).imp fun _ y => shift_odd_indexed_linear_map y, 0, fun g _ => strip_domain_existence g c⟩ : J c ∈ theta_function_properties_trace_identities_and_valuation_bounds O analytic)).toAlgebra
  have st : ∀ g : quadratic_form_bound_span u e t, ∀ x ∈ theta_function_properties_trace_identities_and_valuation_bounds O analytic, (quadratic_form_bound_span u e t).subtype g x ∈ theta_function_properties_trace_identities_and_valuation_bounds O analytic := fun g x ⟨⟨m, v⟩, m', v'⟩ =>
    ⟨⟨m, (growth_subalgebra g.1 m x ▸ galois_stability_of_O a g.2.1 v :)⟩, m', fun g' w => (congrArg (·.1 x) (show g' * g = g * (g⁻¹ * g' * g) by group)).trans
      (congrArg g.1 (v' _ ((hN m').1.conj_mem' _ w _)))⟩
  let α : quadratic_form_bound_span u e t →* theta_function_properties_trace_identities_and_valuation_bounds O analytic ≃ₐ[ℚ_[p]] theta_function_properties_trace_identities_and_valuation_bounds O analytic := .mk' (fun g => .ofRingEquiv (f := lift_zmod_equidistribution_approximation _ _ st g) fun c => Subtype.ext (strip_domain_existence g c))
    fun _ _ => AlgEquiv.ext fun _ => rfl
  let ν : theta_function_properties_trace_identities_and_valuation_bounds O analytic → ℝ := fun x => ⨆ g : quadratic_form_bound_span u e t, u'.v.ν (s (g.1 x))
  have le : ∀ (x : theta_function_properties_trace_identities_and_valuation_bounds O analytic) (g : quadratic_form_bound_span u e t), u'.v.ν (s (g.1 x)) ≤ ν x := fun x => le_ciSup (x.2.1.elim fun m v =>
    ⟨p ^ m, Set.forall_mem_range.2 fun g => by
      have := infl_s_le_iterate a g1 (galois_stability_of_O a g.2.1 v)
      rwa [growth_subalgebra, map_mul, map_mul, map_pow, map_pow, map_natCast, u'.v.hp.2, inv_pow, inv_mul_le_one₀ (pow_pos q0 m)] at this⟩)
  have nn := u'.v.ν.nonneg
  have sj := ring_hom_eq_j (u := u') (s.comp J) fun c => infl_s_le_iterate a g1 (shift_odd_indexed_linear_map (galois_sum_bound c))
  have hν : ultrametric_norm_structure (p := p) ν := ⟨fun x => (nn _).trans (le x 1), by simp [ν], fun x y => ciSup_le fun g => by
      rw [Subring.coe_add, map_add, map_add]; exact (u'.v.le_add_dup _ _).trans (max_le_max (le x g) (le y g)), fun x y => ciSup_le fun g => by
      rw [Subring.coe_mul, map_mul, map_mul, map_mul]; exact mul_le_mul (le x g) (le y g) (nn _) ((nn _).trans (le x g)),
    fun c x => ciSup_le fun g => by
      rw [show (c • x).1 = J c * x from rfl, map_mul, strip_domain_existence, map_mul, map_mul, show s (J c) = _ from sj c, (u'.hj c).2]
      exact mul_le_mul_of_nonneg_left (le x g) (norm_nonneg _),
    fun x z => Subtype.ext ((map_eq_zero s).1 (u'.v.ν.eq_zero.1 (((le x 1).trans_eq z).antisymm (nn _))))⟩
  have n1 : ∀ x : theta_function_properties_trace_identities_and_valuation_bounds O analytic, ν x ≤ 1 ↔ x.1 ∈ O := fun x => ⟨fun l => x.2.1.elim fun m v => fiber_norm_scaling p u e t O h2 a h u' s x m g1 g2 v
    fun σ w => (le x ⟨σ, w⟩).trans l, fun v => ciSup_le fun g => infl_s_le_iterate a g1 (galois_stability_of_O a g.2.1 v)⟩
  have col_dot_symm := (c_vertex_element fin_n_vector fr p_lifts_to_ring h2 a h).2
  have ext : ∀ (s₀ : O →+* ℂ) (s' : growth_bound_structure p O →+* ℂ), (∀ (x : growth_bound_structure p O) (m : ℕ) h, (p : ℂ) ^ m * s' x = s₀ ⟨p ^ m * x, h⟩) → ∀ (τ : fixed_weight_structure)
      (g : quadratic_form_bound_span u e t), (∀ x x' : O, g.1 x = x' → τ (s₀ x) = s₀ x') → ∀ x x' : growth_bound_structure p O, g.1 x = x' → τ (s' x) = s' x' :=
    fun s₀ s' k τ g w x x' y => x.2.elim fun m v => mul_left_cancel₀ (pow_ne_zero m approx_const) (by
      have y' : g.1 (p ^ m * x) = p ^ m * x' := by rw [growth_subalgebra, y]
      rw [← growth_subalgebra, k x m v, k x' m (y' ▸ galois_stability_of_O a g.2.1 v)]
      exact w _ _ y')
  have on : ∀ z, ∃ g : quadratic_form_bound_span u e t, z = cast_to_complex u e t g ∧ ∀ x ∈ growth_bound_structure p O, u'.v.ν (s (g.1 x)) = u'.v.ν (s x) := fun z => by
    obtain ⟨τ, m, c⟩ := (shifted_finsupp_construction p u').2.1 z
    obtain ⟨g, c1, c2⟩ := col_dot_symm u' (s.comp O.subtype) (fun x v => (u'.hW _).2 ⟨v.elim (fun ⟨f, y⟩ => (congrArg s y ▸ ((u'.hW _).1 (g1 f).1).1 :))
      fun ⟨j, y⟩ => (congrArg s y ▸ g2 j :), infl_s_le_iterate a g1 x.2⟩) τ m
    exact ⟨g, c1 z c, fun x v => (congrArg _ (ext _ (s.comp (growth_bound_structure p O).subtype) (fun x m _ => by simp) τ g c2 ⟨x, v⟩
      ⟨_, v.imp fun m v => (growth_subalgebra g.1 m x ▸ galois_stability_of_O a g.2.1 v :)⟩ rfl).symm).trans (m.1 _)⟩
  have cross_block_apply : ∀ j, epsilon_M p j ∈ O := fun j => root_of_unity_in_subring a h j (primitive_root_exp_is_primitive j).pow_eq_one (Subring.subset_closure (.inr (.inr rfl)))
  let ζ : ℕ → theta_function_properties_trace_identities_and_valuation_bounds O analytic := fun j => ⟨epsilon_M p j, subring_le_localization_cyclotomic_galois_valuation (cross_block_apply j), j, fun g v => (nz j g).1 (((hN j).2.2 g).1 v).2⟩
  have submatrix_2 : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (p : ℝ) ^ (-m : ℤ) ≤ ε := fun ε y => (PadicInt.exists_pow_neg_lt p y).imp fun _ => le_of_lt
  have T : (normed_algebra_instance_from_ultrametric hν α (cast_to_complex u e t) (Set.range N)).hypotheses_structure_linearization_hypotheses ζ ⊤ := by
    refine ⟨h2, fun g x => (Equiv.mulRight (G := quadratic_form_bound_span u e t) g).surjective.iSup_comp fun g => u'.v.ν (s (g.1 x.1)), ?_, fun ε y =>
      (submatrix_2 ε y).elim fun m l => ⟨_, ⟨m, rfl⟩, fun g v => (((hN m).2.2 g).1 v).2.trans l⟩, ⟨dense_univ, fun y _ => ⟨fun _ => trivial,
        y.2.2.elim fun m v => ⟨_, ⟨m, rfl⟩, fun g w => Subtype.ext (v g w)⟩⟩⟩, ?_, ⟨Subtype.ext (show epsilon_M p 0 = 1 by simpa using (primitive_root_exp_is_primitive (p := p) 0).pow_eq_one),
      Subtype.ext ((map_sum (theta_function_properties_trace_identities_and_valuation_bounds O analytic).subtype _ _).trans ((by simpa using primitive_root_exp_is_primitive (p := p) 1 : IsPrimitiveRoot (epsilon_M p 1) p).geom_sum_eq_zero
        (Fact.out : p.Prime).one_lt)), fun j => ⟨Subtype.ext (zeta_pow_succ_eq_zeta j), (n1 _).2 (cross_block_apply j), fun g => Subtype.ext
          (Z_F_family g.1 j _ (primitive_root_exp_is_primitive j).pow_eq_one)⟩⟩, fun x _ f l => ?_⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, i, -⟩ := hN m
      refine ⟨‹_›, i, Set.forall_mem_range.2 fun m' => ⟨_, ⟨max m m', rfl⟩, le_inf (analytic le_sup_left) (analytic le_sup_right)⟩,
        (cons_zero_extend (p := p) i.index_ne_zero).imp fun ε y => ⟨y.1, fun w l => ?_⟩⟩
      obtain ⟨v, rfl⟩ := y.2 w l
      obtain ⟨g, rfl, -⟩ := on v
      exact ⟨_, (N m).pow_index_mem g, map_pow (cast_to_complex u e t) _ _⟩
    · rintro _ ⟨m, rfl⟩
      obtain ⟨_, _, i⟩ := hN m
      obtain ⟨j, k, x, y, c1, c2, abs_le_one_cases⟩ := ext_galois_basis fin_n_vector fr sp h2 a h g1 g2 (N m) (b m) (bound_iterated m) (index_three m) (k_leq_R_bound m) fun g v w =>
        card_le_two_pow_T m g fun z => w ((i g).2 ⟨z, (nz m g).2 (phi_zero_iff_valuation_lt_one.1 v m)⟩)
      have c0 : ∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ theta_function_properties_trace_identities_and_valuation_bounds O analytic := fun w v => ⟨(c1 w v).1, max j m, fun g z => galois_fixes_subfield_closure
        ((nz j g).1 (((hN j).2.2 g).1 (analytic le_sup_left z)).2) (k_leq_R_bound m g (analytic le_sup_right z)) (c1 w v).2.1⟩
      have main_result_step_three : ∀ w : theta_function_properties_trace_identities_and_valuation_bounds O analytic, (∃ i, w.1 = x i ∨ w.1 = y i) → (∀ g ∈ N m ⊓ (cast_to_complex u e t).ker, α g w = w) ∧ ν w ≤ p := fun w v =>
        ⟨fun g z => Subtype.ext (galois_fixes_subfield_closure (phi_zero_iff_valuation_lt_one.1 z.2 j) (k_leq_R_bound m g z.1) (c1 w v).2.1), ciSup_le fun g => by
          obtain ⟨g', d1, d2⟩ := on (cast_to_complex u e t g)
          rw [← mul_inv_cancel_left g' g]
          exact (d2 _ (st (g'⁻¹ * g) _ w.2).1).trans_le ((c1 w v).2.2 (g'⁻¹ * g) (by
            rw [MonoidHom.mem_ker, map_mul, map_inv, d1, inv_mul_cancel]))⟩
      refine ⟨_, fun i => ⟨x i, c0 _ ⟨i, .inl rfl⟩⟩, fun i => ⟨y i, c0 _ ⟨i, .inr rfl⟩⟩, ⟨y 0, c0 _ ⟨0, .inr rfl⟩⟩, fun w v => ⟨trivial,
        main_result_step_three w (v.elim (fun z => ⟨0, .inr (congrArg Subtype.val z)⟩) (Exists.imp fun _ => Or.imp (congrArg Subtype.val)
          (congrArg Subtype.val)))⟩, fun g v => Subtype.ext (((map_sum (theta_function_properties_trace_identities_and_valuation_bounds O analytic).subtype _ _).trans (c2 g v)).trans
            (apply_ite Subtype.val _ _ _).symm), Subtype.ext (((theta_function_properties_trace_identities_and_valuation_bounds O analytic).subtype.toAddMonoidHom.map_finsum
              (Set.toFinite (α := (cast_to_complex u e t).ker ⧸ (N m).subgroupOf (cast_to_complex u e t).ker) _)).trans abs_le_one_cases)⟩
    · obtain ⟨j, v⟩ := (eventually_in_subfield_closure a h ∅ (x := x.1) fun g w _ => congrArg Subtype.val (f g w)).exists
      obtain ⟨P, y⟩ : x.1 ∈ (Polynomial.eval₂RingHom (bounded_matrix_approximation_condition e (t j) 1).subtype (epsilon_M p j)).range := Subring.closure_le.2 (by
        rintro z (w | rfl | rfl)
        exacts [⟨.C ⟨z, Subring.subset_closure (.inl w)⟩, Polynomial.eval₂_C _ _⟩, ⟨.C ⟨_, Subring.subset_closure (.inr (.inl rfl))⟩,
          Polynomial.eval₂_C _ _⟩, ⟨.X, Polynomial.eval₂_X _ _⟩])
        (normal_form_exists fin_n_vector fr h2 a h j (primitive_root_exp_is_primitive j).pow_eq_one ((n1 x).1 l) (by simpa only [coe_empty, Set.union_empty, Subfield.closure_eq] using v))
      have c0 : ∀ (c : bounded_matrix_approximation_condition e (t j) 1) (g : quadratic_form_bound_span u e t), g.1 c = c := fun c g =>
        (Subring.closure_le (t := g.1.toRingHom.eqLocus (RingHom.id ℂ))).2 (by
          rintro _ (⟨f, rfl⟩ | rfl | rfl)
          exacts [g.2.1 f, g.2.2 j, map_one g.1]) c.2
      have c1 := fun c : bounded_matrix_approximation_condition e (t j) 1 => root_of_unity_in_subring a h j (one_pow _) c.2
      rw [show x = ∑ i ∈ range (P.natDegree + 1), (⟨_, subring_le_localization_cyclotomic_galois_valuation (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ * ζ j ^ i : theta_function_properties_trace_identities_and_valuation_bounds O analytic) from
        Subtype.ext ((map_sum (theta_function_properties_trace_identities_and_valuation_bounds O analytic).subtype _ _).trans ((Polynomial.eval₂_eq_sum_range _ _).symm.trans y)).symm]
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨(⟨_, subring_le_localization_cyclotomic_galois_valuation (c1 (P.coeff i)), 0, fun g _ => c0 _ g⟩ : theta_function_properties_trace_identities_and_valuation_bounds O analytic), trivial, j, i,
        fun g _ => Subtype.ext (c0 _ g), ((n1 _).2 (c1 _)).trans q_bracket_bound.le, rfl⟩
  obtain ⟨S, ι, κ, c1, T', c2, abs_le_one_cases, main_result_step_three, linear_bound_coefficient⟩ := cp p _ _ T
  have mk : ∀ N' : Subgroup S.G, ∀ g, κ.symm g ∈ N' ↔ g ∈ N'.map κ.toMonoidHom := fun _ _ => Subgroup.mem_map_equiv.symm
  refine ⟨S, (quadratic_form_bound_span u e t).subtype.comp κ.toMonoidHom, ⟨_, _, T'⟩, c1, Set.ext fun σ => ⟨fun ⟨g, y⟩ => y ▸ (κ g).2, fun v =>
    ⟨κ.symm ⟨σ, v⟩, congrArg Subtype.val (κ.apply_symm_apply _)⟩⟩, fun ε y => (submatrix_2 ε y).elim fun m l => ⟨(N m).comap κ.toMonoidHom,
      (main_result_step_three _).2 ⟨m, (Subgroup.map_comap_eq_self_of_surjective κ.surjective _).symm⟩, fun g v i j => by
        rw [← almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.J.preserves_one_algebraic_element_uniqueness]; exact ((((hN m).2.2 _).1 v).1 i j).trans l⟩, fun u₀ S₀ ι₀ k₀ s₀ M w => ?_⟩
  obtain ⟨s', k⟩ := extension_criterion (p := p) s₀
  have kappa_injective : ∀ (x : growth_bound_structure p O) v, s' x = s₀ ⟨x, v⟩ := fun x v => by simpa using k x 0 (by simpa using v)
  have matrix_right_inverse := bound_20beta_times_pow a s₀ fun x v => w x (.inl v)
  let φ : theta_function_properties_trace_identities_and_valuation_bounds O analytic →+* ℂ := s'.comp (Subring.inclusion inf_le_left)
  have unit_shift_lemma : ∀ x : theta_function_properties_trace_identities_and_valuation_bounds O analytic, x.1 ∈ O → u₀.v.ν (φ x) ≤ 1 := fun x v => (congrArg _ (kappa_injective ⟨x, x.2.1⟩ v)).trans_le (matrix_right_inverse _)
  have matrix_left_inverse := ring_hom_eq_j (u := u₀) (φ.comp (algebraMap _ _)) fun c => unit_shift_lemma _ (shift_odd_indexed_linear_map (galois_sum_bound c))
  obtain ⟨f, f1, f2⟩ := linear_bound_coefficient S₀ ⟨ι₀.toRingHom.comp φ, fun c => (congrArg ι₀ (matrix_left_inverse c)).trans (M.cp.2.2 c).symm⟩ M.cp.1 fun x =>
    (M.cp.2.1 _).trans_le (not_lt.1 fun l => by
      obtain ⟨d, i, i_two_ge_one, inv_gamma_mul_eq_one⟩ := val_power_bound (p := p) (norm_nonneg _) l
      have := unit_shift_lemma _ ((n1 _).1 (((norm_smul ((p : ℚ_[p]) ^ i) (x ^ d)).trans_le (by
        rw [Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos q0 _)]; exact (norm_pow_le x d).trans i_two_ge_one))))
      change u₀.v.ν (φ (algebraMap ℚ_[p] (theta_function_properties_trace_identities_and_valuation_bounds O analytic) _ * @id (theta_function_properties_trace_identities_and_valuation_bounds O analytic) x ^ d)) ≤ 1 at this
      rw [map_mul, map_mul, map_pow, map_pow, show φ _ = _ from matrix_left_inverse _, (u₀.hj _).2, Padic.norm_p_zpow, zpow_neg,
        inv_mul_le_one₀ (zpow_pos q0 _)] at this
      exact inv_gamma_mul_eq_one.not_ge this)
  replace f1 : ∀ x : theta_function_properties_trace_identities_and_valuation_bounds O analytic, f (ι x) = ι₀ (φ x) := fun x => DFunLike.congr_fun f1 x
  have bilinear_form_g_invariance : ∀ g, k₀ g ∈ u₀.G ∅ := fun g => M.p_adic_main_theorem.2.1 ▸ ⟨g, rfl⟩
  have A_factorial_bound : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => (one_mul ‖x‖).symm ▸ f2 x
  refine ⟨f, f2, fun N' v => ?_, fun y y' x z => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_)⟩
  · obtain ⟨m, q⟩ := (main_result_step_three _).1 v
    refine (M.cocycle_ray_open.2 (insert (epsilon_M p m) ((b m).attach.image fun x : b m => s₀ ⟨x.1, index_three m _ x.2⟩)) ((forall_mem_insert _ _ _).2
      ⟨(IsIntegral.of_pow (pp (p := p) m) (by rw [(primitive_root_exp_is_primitive m).pow_eq_one]; exact isIntegral_one)).isAlgebraic, forall_mem_image.2 fun x _ => ?_⟩)).imp
      fun N₀ v₀ => ⟨v₀.1, fun σ z => ?_⟩
    · letI := (Subring.inclusion shift_odd_indexed_linear_map).toAlgebra
      exact (((isIntegral_algHom_iff (⟨O.subtype, fun _ => rfl⟩ : O →ₐ[e.range] ℂ) O.subtype_injective).1
        ((a.int _).1 (index_three m _ x.2))).map_of_comp_eq ((s₀.comp (Subring.inclusion shift_odd_indexed_linear_map)).codRestrict u₀.K fun y =>
          ((u₀.hW _).1 (w _ (.inl y.2))).1) s₀ rfl).isAlgebraic
    obtain ⟨g, d1, d2⟩ := col_dot_symm u₀ s₀ w _ (bilinear_form_g_invariance σ)
    have d3 := (v₀.2 σ z).2.2
    have ceil_t_pow : κ (κ.symm g) = g := κ.apply_symm_apply g
    refine ⟨κ.symm g, (mk _ _).2 (q ▸ ((hN m).2.2 g).2 ⟨by_contra fun y => ?_, by
      rw [← d1 _ (Z_F_family _), ← zmod_pow_zero_iff_norm_bound, map_sub, map_one, sub_eq_zero]; exact cyclotomic_char_trivial_iff_fixed_zeta.2 (d3 _ (mem_insert_self _ _))⟩),
      (d1 _ (M.p_adic_main_theorem.2.2 σ).1).trans (((abs_le_one_cases _).1.trans (congrArg _ ceil_t_pow)).symm), fun x x' y => d2 x x' ((congrArg (·.1 x.1) ceil_t_pow).symm.trans y), fun x => congrFun
        (DenseRange.equalizer (f := ι) T'.submatrix_2.1 (A_factorial_bound.comp (AddMonoidHomClass.isometry_of_norm _ (T'.iso _)).continuous)
          ((AddMonoidHomClass.isometry_of_norm (S₀.a σ) (ι₀.surjective.forall.2 fun x => by
            rw [(M.p_adic_main_theorem.2.2 σ).2, M.cp.2.1, M.cp.2.1, (bilinear_form_g_invariance σ).1])).continuous.comp A_factorial_bound) (funext fun x => ?_)) x⟩
    · obtain ⟨l, d, x, x', v1, v2⟩ := card_le_two_pow_T m g y
      have := congrArg s₀ (show ∑ i, (⟨_, index_three m _ (v1 i).1⟩ : O) * (⟨_, galois_stability_of_O a g.2.1 (index_three m _ (v1 i).2)⟩ - ⟨_, index_three m _ (v1 i).2⟩) = p ^ l from
        Subtype.ext ((map_sum O.subtype _ _).trans (v2.trans (by simp))))
      rw [map_sum, map_pow, map_natCast] at this
      exact pow_ne_zero l approx_const (this.symm.trans (sum_eq_zero fun i _ => by
        rw [map_mul, map_sub, ← d2 ⟨_, index_three m _ (v1 i).2⟩ ⟨_, galois_stability_of_O a g.2.1 (index_three m _ (v1 i).2)⟩ rfl,
          d3 _ (mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨_, (v1 i).2⟩))),
          sub_self, mul_zero]))
    · change f (S.a _ (ι x)) = S₀.a σ (f (ι x))
      erw [(abs_le_one_cases _).2, ceil_t_pow, f1, f1, (M.p_adic_main_theorem.2.2 σ).2]
      exact congrArg ι₀ (ext s₀ s' k _ g d2 _ _ rfl).symm
  · subst y
    obtain ⟨_, ⟨y, rfl⟩, d⟩ := T'.submatrix_2.1.exists_dist_lt x ε0
    rw [dist_eq_norm] at d
    rw [zero_add, ← sub_add_cancel x (ι y)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le d.le ((c2 y).trans_le (ciSup_le fun g => ?_)))
    have := (f2 _).trans (((T'.iso (κ.symm g) _).trans_lt d).le)
    erw [map_sub, map_sub, z, zero_sub, norm_neg, (abs_le_one_cases _).2, κ.apply_symm_apply, f1, M.cp.2.1] at this
    refine le_of_eq_of_le (congrArg _ ((α g y).2.1.elim fun m v => mul_left_cancel₀ (pow_ne_zero m (approx_const (p := p))) ?_)) this
    exact Eq.symm ((k _ m v).trans ((y' _).trans (by rw [map_mul, map_pow, map_natCast]; rfl)))

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.cyclotomic_galois_valuation
