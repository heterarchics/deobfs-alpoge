import Proofs.ultrametric_norm_padic_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.cyclotomic_galois_valuation
open p_adic_galois_framework Finset geometric_nullstellensatz_condition
variable {p : ℕ} [Fact p.Prime] {u u' : p_adic_field_data p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {O : Subring ℂ} {s : ℂ →+* ℂ}
theorem closure_implies_universe_membership (F : ℕ → Subfield ℂ) (monomial_to_poly : Monotone F) (al : ∀ j (x : ℂ), IsAlgebraic (F j) x) [Algebra.IsAlgebraic ↥(⨆ j, F j) ℂ]
    (b : Finset ℂ) : ∀ᶠ j in Filter.atTop, ∀ z ∈ Subfield.closure (F j ∪ b : Set ℂ), z ∈ ⨆ j, F j → z ∈ F j := by
  have q : ∀ c : ↥(⨆ j, F j), ∀ᶠ j in Filter.atTop, c.1 ∈ F j := fun c =>
    ((Subfield.mem_iSup_of_directed monomial_to_poly.directed_le).1 c.2).elim fun i h => (Filter.eventually_ge_atTop i).mono fun j l => monomial_to_poly l h
  have le := le_iSup F
  generalize ⨆ j, F j = K at *
  let L := IntermediateField.adjoin K (b : Set ℂ)
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let v := Module.finBasis K L
  have q' : ∀ z : L, ∀ᶠ j in Filter.atTop, ∀ i, (v.repr z i).1 ∈ F j := fun z => Filter.eventually_all.2 fun i => q _
  filter_upwards [q' 1, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => q' (v i * v k),
    Filter.eventually_all.2 fun x : b => q' ⟨x, IntermediateField.subset_adjoin _ _ x.2⟩] with j h1 h2 h3 z m m'
  let A : Subalgebra (F j) ℂ :=
    { carrier := {z | ∃ y : L, y.1 = z ∧ ∀ i, (v.repr y i).1 ∈ F j}
      add_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y + y', a ▸ a' ▸ rfl, fun i => by rw [map_add]; exact add_mem (c i) (c' i)⟩
      mul_mem' := fun ⟨y, a, c⟩ ⟨y', a', c'⟩ => ⟨y * y', a ▸ a' ▸ rfl, fun l => by
        rw [← v.sum_repr y, ← v.sum_repr y', sum_mul_sum]
        simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
          AddSubmonoidClass.coe_finset_sum]
        exact sum_mem fun i _ => sum_mem fun k _ => mul_mem (mul_mem (c i) (c' k)) (h2 i k l)⟩
      algebraMap_mem' := fun c => ⟨(⟨c, le j c.2⟩ : K) • 1, mul_one _, fun i => by rw [map_smul]; exact mul_mem c.2 (h1 i)⟩ }
  obtain ⟨y, a, c⟩ := (Subfield.closure_le (t := (A.toIntermediateField fun x h =>
    A.inv_mem_of_algebraic (x := ⟨x, h⟩) (al j x)).toSubfield)).2 (by
      rintro x (h | h)
      exacts [A.algebraMap_mem ⟨x, h⟩, ⟨_, rfl, h3 ⟨x, h⟩⟩]) m
  obtain rfl : y = (⟨z, m'⟩ : K) • 1 := Subtype.ext (a.trans (mul_one z).symm)
  obtain ⟨i, w⟩ := Finsupp.ne_iff.1 (v.repr.map_ne_zero_iff.2 (one_ne_zero (α := L)))
  have := c i
  rw [map_smul] at this
  exact mul_div_cancel_right₀ z (fun y => w (Subtype.ext y) : (v.repr 1 i).1 ≠ 0) ▸ div_mem this (h1 i)
def lift_zmod_equidistribution_approximation {G : Type} [Group G] (k : G →* fixed_weight_structure) (S : Subring ℂ) (h : ∀ g, ∀ x ∈ S, k g x ∈ S) : G →* S ≃+* S :=
  .mk' (fun g => ⟨⟨fun x => ⟨_, h g _ x.2⟩, fun x => ⟨_, h g⁻¹ _ x.2⟩, fun x => Subtype.ext (show k g⁻¹ (k g x) = x by
    rw [map_inv]; exact (k g).symm_apply_apply _), fun x => Subtype.ext (show k g (k g⁻¹ x) = x by
      rw [map_inv]; exact (k g).apply_symm_apply _)⟩,
    fun _ _ => Subtype.ext (map_mul _ _ _), fun _ _ => Subtype.ext (map_add _ _ _)⟩) fun g g' =>
    RingEquiv.ext fun x => Subtype.ext (congrArg (· x.1) (map_mul k g g'))
def epsilon_M (p j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ j : ℕ))
theorem primitive_root_exp_is_primitive (j : ℕ) : IsPrimitiveRoot (epsilon_M p j) (p ^ j) := Complex.isPrimitiveRoot_exp _ (pp j).ne'
theorem zeta_pow_succ_eq_zeta (j : ℕ) : epsilon_M p (j + 1) ^ p = epsilon_M p j := by
  have := approx_const (p := p)
  rw [epsilon_M, epsilon_M, ← Complex.exp_nat_mul]
  congr 1; push_cast; field_simp; ring
theorem Z_F_family (σ : fixed_weight_structure) : acts_as_p_power_frobenius σ (cyclotomicCharacter ℂ p σ) := fun i ζ h => by
  haveI : ∀ i, NeZero ((p ^ i : ℕ) : ℂ) := fun i => ⟨Nat.cast_ne_zero.2 (pp i).ne'⟩
  exact (cyclotomicCharacter.spec p σ ζ h).trans (congrArg _ (ZMod.val_cast_of_lt (PadicInt.appr_lt _ i)))
theorem cyclotomic_char_trivial_iff_fixed_zeta {σ : fixed_weight_structure} {j : ℕ} : PadicInt.toZModPow j (cyclotomicCharacter ℂ p σ).1 = 1 ↔ σ (epsilon_M p j) = epsilon_M p j := by
  have o := Z_F_family (p := p) 1 j _ (primitive_root_exp_is_primitive j).pow_eq_one
  rw [map_one] at o
  rw [Z_F_family σ j _ (primitive_root_exp_is_primitive j).pow_eq_one, ← map_one (PadicInt.toZModPow (p := p) j)]
  exact ⟨fun h => (congrArg _ ((ZMod.val_cast_of_lt (PadicInt.appr_lt _ j)).symm.trans ((congrArg ZMod.val h).trans
    (ZMod.val_cast_of_lt (PadicInt.appr_lt _ j))))).trans o.symm, fun h => congrArg (Nat.cast : ℕ → ZMod (p ^ j))
      ((primitive_root_exp_is_primitive j).pow_inj (PadicInt.appr_lt _ _) (PadicInt.appr_lt _ _) (h.trans o))⟩
variable (u e t) in
def quadratic_form_bound_span : Subgroup fixed_weight_structure where
  carrier := tower_fixed_subgroup u e t
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun {a _} h h' => ⟨fun f => (congrArg a (h'.1 f)).trans (h.1 f), fun f => (congrArg a (h'.2 f)).trans (h.2 f)⟩
  inv_mem' := fun {a} h => ⟨fun f => a.symm_apply_eq.2 (h.1 f).symm, fun f => a.symm_apply_eq.2 (h.2 f).symm⟩
variable (u e t) in
def cast_to_complex : quadratic_form_bound_span u e t →* ℤ_[p]ˣ := (cyclotomicCharacter ℂ p).comp (quadratic_form_bound_span u e t).subtype
theorem phi_zero_iff_valuation_lt_one {g : quadratic_form_bound_span u e t} : g ∈ (cast_to_complex u e t).ker ↔ ∀ j, g.1 (epsilon_M p j) = epsilon_M p j :=
  (Units.ext_iff.trans PadicInt.ext_of_toZModPow.symm).trans (forall_congr' fun j => by rw [← cyclotomic_char_trivial_iff_fixed_zeta, Units.val_one, map_one]; rfl)
abbrev equivariant_function_space (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ) (j : ℕ) : Subfield ℂ := Subfield.closure (e.range ∪ {t j, epsilon_M p j} : Set ℂ)
theorem subfield_monotone (h : triangular_group_structure u e t) : Monotone (equivariant_function_space e t) := monotone_nat_of_le_succ fun j => Subfield.closure_le.2 (by
  rintro _ (v | rfl | rfl)
  exacts [Subfield.subset_closure (.inl v), h.2 j ▸ pow_mem (Subfield.subset_closure (.inr (.inl rfl))) _,
    zeta_pow_succ_eq_zeta (p := p) j ▸ pow_mem (Subfield.subset_closure (.inr (.inr rfl))) _])
theorem galois_fixes_subfield_closure {j : ℕ} {b : Finset ℂ} {g : quadratic_form_bound_span u e t} (h : g.1 (epsilon_M p j) = epsilon_M p j) (h' : ∀ a ∈ b, g.1 a = a) {x : ℂ}
    (m : x ∈ Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ)) : g.1 x = x :=
  (Subfield.closure_le (t := g.1.toRingHom.eqLocusField (RingHom.id ℂ))).2 (Set.union_subset (Subfield.closure_le.2 (by
    rintro _ (⟨f, rfl⟩ | rfl | rfl)
    exacts [g.2.1 f, g.2.2 j, h])) h') m
theorem eventually_in_subfield_closure (a : is_good_embedding_p_adic_galois_framework u e O) (h : triangular_group_structure u e t) (b : Finset ℂ) {x : ℂ} (f : ∀ g ∈ (cast_to_complex u e t).ker, (∀ a ∈ b, g.1 a = a) → g.1 x = x) :
    ∀ᶠ j in Filter.atTop, x ∈ Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ) := by
  have monomial_to_poly : Monotone fun j => Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ) := fun _ _ l =>
    Subfield.closure_mono (Set.union_subset_union_left _ (subfield_monotone h l))
  obtain ⟨_, q⟩ := group_action_fixes_z a _ monomial_to_poly fun f => Subfield.subset_closure (.inl (Subfield.subset_closure (.inl ⟨f, rfl⟩)))
  generalize (⨆ j, Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ)) = F at *
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) x).2 fun σ =>
    have k : ∀ j, ∀ z ∈ (e.range ∪ {t j, epsilon_M p j} : Set ℂ), σ z = z := fun j z m =>
      σ.commutes ⟨z, (q _).2 ⟨j, Subfield.subset_closure (.inl (Subfield.subset_closure m))⟩⟩
    f ⟨σ.toRingEquiv, fun f => k 0 _ (.inl ⟨f, rfl⟩), fun j => k j _ (.inr (.inl rfl))⟩ (phi_zero_iff_valuation_lt_one.2 fun j => k j _ (.inr (.inr rfl)))
      fun z m => σ.commutes ⟨z, (q _).2 ⟨0, Subfield.subset_closure (.inr m)⟩⟩
  exact ((q _).1 y.2).elim fun i m => (Filter.eventually_ge_atTop i).mono fun j l => monomial_to_poly l m
theorem bound_20beta_times_pow (a : is_good_embedding_p_adic_galois_framework u e O) {u₀ : p_adic_field_data p} (s₀ : O →+* ℂ) (h : ∀ x : O, x.1 ∈ e.range → s₀ x ∈ u₀.W) (x : O) : u₀.v.ν (s₀ x) ≤ 1 := by
  have l : e.range ≤ O := fun y m => (a.int _).2 (isIntegral_algebraMap (x := (⟨y, m⟩ : e.range)))
  obtain ⟨f, m, z⟩ := (a.int _).1 x.2
  exact integral_elem_in_valuation_ball (s₀.comp (Subring.inclusion l)) (fun r => ((u₀.hW _).1 (h _ r.2)).2) ⟨f, m, by
    rw [← Polynomial.hom_eval₂, show Polynomial.eval₂ _ x f = 0 from Subtype.ext ((Polynomial.hom_eval₂ f _ O.subtype x).trans z),
      map_zero]⟩
theorem infl_s_le_iterate (a : is_good_embedding_p_adic_galois_framework u e O) (g : is_p_adic_valuation_cond u e u' s) {x : ℂ} (m : x ∈ O) : u'.v.ν (s x) ≤ 1 :=
  bound_20beta_times_pow a (s.comp O.subtype) (fun _ ⟨f, y⟩ => (congrArg s y ▸ (g f).1 :)) ⟨x, m⟩

open Classical in
theorem ext_galois_basis (fin_n_vector : existence_of_dvr_extension) (fr : h_injectivity_bound) (sp : uniqueness_via_bilinear_form) (h2 : 2 < p) (a : is_good_embedding_p_adic_galois_framework u e O) (h : triangular_group_structure u e t) (g1 : is_p_adic_valuation_cond u e u' s) (g2 : ∀ j, s (t j) ∈ u'.K)
    (N : Subgroup (quadratic_form_bound_span u e t)) [N.Normal] [N.FiniteIndex] (b : Finset ℂ) (bound_iterated : ∀ σ ∈ tower_fixed_subgroup u e t, ∀ x ∈ b, σ x ∈ b)
    (index_three : ∀ x ∈ b, x ∈ O) (k_leq_R_bound : ∀ g ∈ N, ∀ x ∈ b, g.1 x = x) (card_le_two_pow_T : ∀ g ∈ (cast_to_complex u e t).ker, g ∉ N → ∃ (m k : ℕ) (x y : Fin k → ℂ),
      (∀ i, x i ∈ b ∧ y i ∈ b) ∧ ∑ i, x i * (g.1 (y i) - y i) = (p : ℂ) ^ m) :
    ∃ (j n : ℕ) (x y : Fin (n + 1) → ℂ), (∀ w, (∃ i, w = x i ∨ w = y i) → w ∈ growth_bound_structure p O ∧ w ∈ Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ) ∧
      ∀ g ∈ (cast_to_complex u e t).ker, u'.v.ν (s (g.1 w)) ≤ p) ∧ (∀ g ∈ (cast_to_complex u e t).ker, ∑ i, x i * g.1 (y i) = if g ∈ N then 1 else 0) ∧
      ∑ᶠ c : (cast_to_complex u e t).ker ⧸ N.subgroupOf (cast_to_complex u e t).ker, c.out.1.1 (y 0) = 1 := by
  have q_bracket_bound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  generalize hH : (cast_to_complex u e t).ker = H at card_le_two_pow_T ⊢
  have kf : ∀ g : H, ∀ j, g.1.1 (epsilon_M p j) = epsilon_M p j := fun g => phi_zero_iff_valuation_lt_one.1 (hH ▸ g.2)
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  have on : ∀ c : H ⧸ N.subgroupOf H, c ≠ 1 → c.out.1 ∉ N := fun c z m => z (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 m))
  obtain ⟨r, height_zero_real, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ #({1}ᶜ : Finset (H ⧸ N.subgroupOf H)) := by
    obtain ⟨r, l, m⟩ := ((((continuous_pow #({1}ᶜ : Finset (H ⧸ N.subgroupOf H))).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
      (inv_lt_one_of_one_lt₀ q_bracket_bound)).and (lt_mem_nhds one_pos)).exists_lt
    exact ⟨r, m.2, l, m.1⟩
  choose! z z0 integer_matrix_one total_scale using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => sp p u e t O h2 a h u' s b r g1 g2 r1 bound_iterated _ c.out.1.2
    (MonoidHom.mem_ker.1 (hH ▸ c.out.2 : c.out.1 ∈ (cast_to_complex u e t).ker) ▸ Z_F_family (p := p) c.out.1.1) (by
      obtain ⟨m, k, x, y, v, q⟩ := card_le_two_pow_T _ c.out.2 (on c w)
      by_contra! f
      exact pow_ne_zero m approx_const (q.symm.trans (sum_eq_zero fun i _ => by rw [f _ (v i).2, sub_self, mul_zero])))
  obtain ⟨_, -⟩ := group_action_fixes_z a _ (subfield_monotone h) fun f => Subfield.subset_closure (.inl ⟨f, rfl⟩)
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := ((closure_implies_universe_membership _ (subfield_monotone h) (fun j x => J.algebraic_preserved_under_ring_map (RingHom.id ℂ) (fun _ m => Subfield.subset_closure (.inl m)) (a.alg x))
    b).and (Filter.eventually_all.2 fun c : {c : H ⧸ N.subgroupOf H // c ≠ 1} => eventually_in_subfield_closure a h b (x := z c) fun g v w =>
      integer_matrix_one c c.2 _ g.2 (MonoidHom.mem_ker.1 v ▸ Z_F_family (p := p) g.1) w)).exists
  obtain ⟨O', _, _, _, e', i', r'⟩ := fin_n_vector p u e t O h2 a h j _ (primitive_root_exp_is_primitive j).pow_eq_one
  have le : e.range ≤ e'.range := fun x v => r'.ge (Subring.subset_closure (.inl v))
  obtain ⟨n, x, x0, li, snoc_extend⟩ := (fr O' e' b i' fun x v => (integral_over_larger_ring_integral_valuation_subring_3 le ((a.int _).1 (index_three x v))).isAlgebraic).2
  have first_coord_increases : e'.range ≤ O := r'.trans_le (root_of_unity_in_subring a h j (primitive_root_exp_is_primitive j).pow_eq_one)
  have zeta_norm_bounds : ∀ y ∈ e'.range, y ∈ Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ) ∧ ∀ g : H, g.1.1 y = y := fun y v =>
    have w := Subfield.subring_closure_le _ (r'.le v)
    ⟨Subfield.subset_closure (.inl w), fun g => galois_fixes_subfield_closure (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w))⟩
  let S := O ⊓ (Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ)).toSubring
  replace snoc_extend : ∀ y, y ∈ Submodule.span e'.range (Set.range x) ↔ y ∈ S := fun y => (snoc_extend y).trans
    ⟨fun v => ⟨integrally_closed_integral_valuation_subring_3 a (integral_over_larger_ring_integral_valuation_subring_3 first_coord_increases v.2), Subfield.closure_le.2 (Set.union_subset (fun y v => (zeta_norm_bounds y v).1) fun _ v =>
      Subfield.subset_closure (.inr v)) v.1⟩, fun v => ⟨Subfield.closure_le.2 (Set.union_subset (Subfield.closure_le.2 fun y v =>
        Subfield.subset_closure (.inl (r'.ge (Subring.subset_closure v)))) fun _ v => Subfield.subset_closure (.inr v)) v.2,
      integral_over_larger_ring_integral_valuation_subring_3 le ((a.int _).1 v.1)⟩⟩
  let α : H ⧸ N.subgroupOf H →* S ≃+* S := QuotientGroup.lift _ (lift_zmod_equidistribution_approximation ((quadratic_form_bound_span u e t).subtype.comp H.subtype) S fun g y v =>
    ⟨galois_stability_of_O a g.1.2.1 v.1, (Subfield.closure_le (t := Subfield.comap g.1.1.toRingHom
      (Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ)))).2 (Set.union_subset (fun y w =>
      (congrArg (· ∈ Subfield.closure (equivariant_function_space e t j ∪ b : Set ℂ)) (galois_fixes_subfield_closure (b := ∅) (kf g j) nofun (Subfield.subset_closure (.inl w)))).mpr (Subfield.subset_closure (.inl w)))
      fun y w => Subfield.subset_closure (.inr (bound_iterated _ g.1.2 y w))) v.2⟩) fun g v =>
    RingEquiv.ext fun y => Subtype.ext (galois_fixes_subfield_closure (kf g j) (k_leq_R_bound _ v) y.2.2)
  have h_alpha_le_one : ∀ (g : H) y, (α g y).1 = g.1.1 y := fun _ _ => rfl
  have h_max_image : ∀ c y, (α c y).1 = c.out.1.1 y := fun c y => by rw [← h_alpha_le_one, QuotientGroup.out_eq']
  have bs : ∀ y ∈ b, y ∈ S := fun y v => ⟨index_three y v, Subfield.subset_closure (.inr v)⟩
  choose! m k off_diag_param tail_2 v1 v2 using fun (c : H ⧸ N.subgroupOf H) (w : c ≠ 1) => card_le_two_pow_T _ c.out.2 (on c w)
  have : ∀ c, c ≠ 1 → ∃ d ∈ Ideal.span (Set.range fun y => α c y - y), r < u'.v.ν (s d.1) := fun c w =>
    ⟨_, Ideal.subset_span ⟨⟨z c, z0 c w, delta_eq_difference ⟨c, w⟩⟩, rfl⟩, (total_scale c w).trans_eq (congrArg (fun y => u'.v.ν (s (y - _))) (h_max_image c ⟨z c, z0 c w, delta_eq_difference ⟨c, w⟩⟩).symm)⟩
  choose! d d1 d2 using this
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ := dual_rep α (fun i => ⟨x i, (snoc_extend _).1 (Submodule.subset_span ⟨i, rfl⟩)⟩) (Subtype.ext x0) (fun c f q i =>
    Subtype.ext (congrArg (fun z : e'.range => z.1) (Fintype.linearIndependent_iff.1 li (fun i => ⟨c i, r'.ge (normal_form_exists fin_n_vector fr h2 a h j
      (primitive_root_exp_is_primitive j).pow_eq_one (c i).2.1 (delta_x_expansion_sum _ (c i).2.2 ((eventually_in_subfield_closure a h ∅ fun g v _ => congrArg Subtype.val
        (f i (⟨g, hH ▸ v⟩ : H))).exists.elim fun l w => le_iSup (equivariant_function_space e t) l (by simpa using w))))⟩)
      ((sum_congr rfl fun i _ => mul_comm _ _).trans ((map_sum S.subtype _ _).symm.trans (congrArg Subtype.val q))) i))) (fun y => by
    obtain ⟨c, q⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((snoc_extend y).2 y.2)
    exact ⟨fun i => ⟨c i, first_coord_increases (c i).2, (zeta_norm_bounds _ (c i).2).1⟩, fun i g => Subtype.ext ((h_max_image g _).trans ((zeta_norm_bounds _ (c i).2).2 _)),
      Subtype.ext ((map_sum S.subtype _ _).trans ((sum_congr rfl fun i _ => mul_comm _ _).trans q)).symm⟩) (fun c => p ^ m c) d (fun c w => ⟨by
    rw [show (p : S) ^ m c = ∑ i, ⟨_, bs _ (v1 c w i).1⟩ * (α c ⟨_, bs _ (v1 c w i).2⟩ - ⟨_, bs _ (v1 c w i).2⟩) from
      Subtype.ext (by simp [h_max_image, v2 c w])]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩), d1 c w⟩) fun c g => by simp
  rw [prod_pow_eq_pow_sum] at one_le_y_x y2 h_zero_set_cover
  generalize ∑ c ∈ {1}ᶜ, m c = M at one_le_y_x y2 h_zero_set_cover
  have pm := pow_ne_zero M (approx_const (p := p))
  refine ⟨j, n, x, fun i => (Y i).1 / p ^ M, ?_, fun g v => ?_, ?_⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · have := (snoc_extend _).1 (Submodule.subset_span ⟨i, rfl⟩)
      exact ⟨subring_le_localization_cyclotomic_galois_valuation this.1, this.2, fun g _ => (infl_s_le_iterate a g1 (galois_stability_of_O a g.2.1 this.1)).trans q_bracket_bound.le⟩
    refine ⟨⟨M, (mul_div_cancel₀ _ pm).symm ▸ (Y i).2.1⟩, div_mem (Y i).2.2 (pow_mem (natCast_mem _ p) M), fun g v => ?_⟩
    obtain ⟨Z, q⟩ := h_zero_set_cover (⟨g, v⟩ : H) i
    have l := infl_s_le_iterate a g1 Z.2.1
    rw [show Z.1 = (∏ c ∈ {1}ᶜ, (d c).1) * g.1 ((Y i).1 / p ^ M) by
      rw [map_div₀, map_pow, map_natCast, ← mul_div_assoc, eq_div_iff pm, mul_comm]
      simpa [h_alpha_le_one] using congrArg Subtype.val q.symm, map_mul, map_mul, map_prod, map_prod] at l
    rw [← inv_mul_le_one₀ (one_pos.trans q_bracket_bound)]
    refine (mul_le_mul_of_nonneg_right (r2.trans ?_) (u'.v.ν.nonneg _)).trans l
    rw [← prod_const]
    gcongr with c w
    exact (d2 c (by simpa using w)).le
  · have := congrArg Subtype.val (one_le_y_x (⟨g, v⟩ : H))
    simp only [map_div₀, map_pow, map_natCast, ← mul_div_assoc, ← sum_div, div_eq_iff pm]
    simpa [h_alpha_le_one, apply_ite Subtype.val, Subgroup.mem_subgroupOf] using this
  · simp only [finsum_eq_sum_of_fintype, map_div₀, map_pow, map_natCast, ← sum_div, div_eq_iff pm]
    simpa [h_max_image] using congrArg Subtype.val y2

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.cyclotomic_galois_valuation
