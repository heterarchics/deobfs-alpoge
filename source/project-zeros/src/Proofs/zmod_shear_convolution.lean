module
public import Proofs.distance_bounds_modular
public import Proofs.entropy_sparse_bound
public import Proofs.approximation_fixed_point
public import Proofs.sequence_construction_nnreal
public import Proofs.scaled_error_bound_truncation
public import Proofs.cone_sequence_energy
public import Proofs.cone_relation_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.zmod_shear_convolutions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve

variable {p : ℕ} [Fact p.Prime]

theorem zmod_lift_injective_zmod_shear_convolutions {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem zmod_val_cast_compat_zmod_shear_convolutions {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def shear_equiv_zmod (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem independence_add_right {q : ℕ} [NeZero q] {F₁ F₂ : product_finite_type → ZMod q} (h : uniform_random_variable (shifted_pair F₁ F₂)) (c : ZMod q) :
    uniform_random_variable (shifted_pair (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (equiv_is_valid (shear_equiv_zmod q c))


theorem zmod_mul_add_val_compat {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [zmod_val_cast_compat_zmod_shear_convolutions, zmod_val_cast_compat_zmod_shear_convolutions x, zmod_val_cast_compat_zmod_shear_convolutions y, map_add, map_mul, map_natCast]

theorem fst_of_equiv_surjective {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    uniform_fiber_cardinality fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem repack_independence_zmod {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : product_finite_type → ZMod (p ^ (n + 1))} {R R' : product_finite_type → ρ} {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}
    (hu : uniform_random_variable fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = convolution_arg_2 o + v * convolution_arg o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = convolution_arg o) :
    uniform_random_variable fun o => ((convolution_arg_2 o, convolution_arg o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, hypotheses_imply_all_satisfying, hr⟩, product_valuation_bound_relation_valuation_construction, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := zmod_lift_injective_zmod_shear_convolutions hA' hypotheses_imply_all_satisfying
    have hb : b = b' := zmod_lift_injective_zmod_shear_convolutions hB product_valuation_bound_relation_valuation_construction
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (fst_of_equiv_surjective e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem loc_from_covering {Γ : Type} {L : product_finite_type → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : measurable_wrt L (coordinate_projection_probabilistic_independence_bounds I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem perturbation_preserves_approximation_zmod_shear_convolutions {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {η δ : ℝ} {u u' : W.M.F}
    (hu : approximation_within_eta I₀ η u) (h : dist u' u ≤ δ) : approximation_within_eta I₀ (η + δ) u' := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := W.M.F) (coordinate_projection_probabilistic_independence_bounds I₀)
  have hC := hc.1.closed_convex_cone_implies_closed_convex_nonempty hc.2
  unfold approximation_within_eta at *
  calc dist u' (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u') ≤ dist u' (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := proj_minimizes_distance_convex_geometry_busemann hC _ (proj_mem hC u)
    _ ≤ dist u' u + dist u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem dense_approximation_bound_zmod_shear_convolutions {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {Γ Δ : Type} {L : product_finite_type → Γ}
    {Z : product_finite_type → Δ} {δ : ℝ} (hL : measurable_wrt L (coordinate_projection_probabilistic_independence_bounds I₀)) (h : dist (kernel_quotient_path_construction W L) (kernel_quotient_path_construction W Z) ≤ δ) : approximation_within_eta I₀ δ (kernel_quotient_path_construction W Z) := by
  have h0 : approximation_within_eta I₀ 0 (kernel_quotient_path_construction W L) := fixed_point_zero_approximation (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (loc_from_covering hL)) hL)
  simpa using perturbation_preserves_approximation_zmod_shear_convolutions h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

theorem cone_function_is_admissible {n : ℕ} : decreasing_truncated_sequence_prop n (Cone.truncate_at_j n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.truncate_at_j; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.truncate_at_j; split_ifs <;> simp
  · unfold Cone.truncate_at_j; split_ifs <;> first | omega | simp
  · unfold Cone.truncate_at_j; simp [show ¬ m < n by omega]

open measurable_bounded_integrals in
theorem admissible_decomposition_adds_cone {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : decreasing_truncated_sequence_prop n ω) :
    om_plus_one_truncated ω n = ω + Cone.truncate_at_j n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [om_plus_one_truncated, Cone.truncate_at_j, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open measurable_bounded_integrals in
theorem convolution_lift_mod_p (hW : prime_interval_and_condition_prop) {n : ℕ} {ρ' : Type} {A : product_finite_type → ZMod (p ^ (n + 1))} {C_valuation_submodule_constructions_2 : product_finite_type → ρ'}
    {commutes_with_ad F₂ : product_finite_type → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : decreasing_truncated_sequence_prop n ω)
    (h_main_bound_3 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = commutes_with_ad o) (hU : uniform_random_variable (shifted_pair commutes_with_ad F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), C_valuation_submodule_constructions_2 o)) (shifted_pair commutes_with_ad F₂)) :
    (mollifier_function_construction S n ω commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂) ⊞₂ kernel_quotient_path_construction W (shifted_pair A C_valuation_submodule_constructions_2) =
      (mollifier_function_construction S n (om_plus_one_truncated ω n) commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂) ⊞₂ kernel_quotient_path_construction W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), C_valuation_submodule_constructions_2 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : product_finite_type → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), C_valuation_submodule_constructions_2 o) with one_point_weighted_sum_probabilistic_independence_bounds
  have hL : uniform_random_variable commutes_with_ad := hU.fst_2
  have h_kernel_bound_2 : mollifier_function_construction S n (Cone.truncate_at_j n 1) commutes_with_ad = kernel_quotient_path_construction W commutes_with_ad := by
    rw [Cone.cone_constant_one_identity S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, residual_map]
  have h_intro_11 : Indep commutes_with_ad Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : kernel_quotient_path_construction W (shifted_pair A C_valuation_submodule_constructions_2) = kernel_quotient_path_construction W commutes_with_ad ⊞₂ kernel_quotient_path_construction W Z := by
    have h1 : kernel_quotient_path_construction W (shifted_pair A C_valuation_submodule_constructions_2) = kernel_quotient_path_construction W (shifted_pair commutes_with_ad Z) := by
      apply W_eq_of_mutual_equiv
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have h_is_open_2 : A o = A o' := zmod_lift_injective_zmod_shear_convolutions ((h_main_bound_3 o).trans (h1.trans (h_main_bound_3 o').symm)) h3
        show (A o, C_valuation_submodule_constructions_2 o) = (A o', C_valuation_submodule_constructions_2 o')
        rw [h_is_open_2, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (commutes_with_ad o, (((((A o)).val / p ^ n : ℕ) : ZMod p), C_valuation_submodule_constructions_2 o)) = (commutes_with_ad o', (((((A o')).val / p ^ n : ℕ) : ZMod p), C_valuation_submodule_constructions_2 o'))
        rw [← h_main_bound_3 o, ← h_main_bound_3 o', h1, h2]
    rw [h1, (indep_pair_map_add_and_orthogonal h_intro_11).1]
  have hB : mollifier_function_construction S n (om_plus_one_truncated ω n) commutes_with_ad = mollifier_function_construction S n ω commutes_with_ad ⊞₂ kernel_quotient_path_construction W commutes_with_ad := by
    rw [admissible_decomposition_adds_cone hω, Cone.cone_construction_additive S hω cone_function_is_admissible hL, h_kernel_bound_2]
  obtain ⟨ℒ, convex_set_exists, hmem, hfix, -⟩ := S.existence_orthogonal_cone_family (uniform_random_variable.vec_pair hU)
  have hu : mollifier_function_construction S n ω commutes_with_ad ∈ ℒ := hmem 0 _ (Cone.cone_construction_forms_cone S hω)
  have hw : mollifier_function_construction S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.cone_construction_forms_cone S hω)
  have hf : kernel_quotient_path_construction W commutes_with_ad ∈ ℒ := h_kernel_bound_2 ▸ hmem 0 _ (Cone.cone_construction_forms_cone S cone_function_is_admissible)
  have discrete_gaussian_lattice : measurable_wrt (fun o (α : Fin 2) => ![commutes_with_ad, F₂] α o) (shifted_pair commutes_with_ad F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have stabilizer_fixes : ∀ x ∈ ℒ, stabilizer_of_coloring (shifted_pair commutes_with_ad F₂) x := fun x hx => (hfix x hx).2.mono discrete_gaussian_lattice
  have key := (dist_add_indep_eq (W := W) hI (loc_implies_of_construction hI.1) (W_Z_satisfies_predicate hI.1) (stabilizer_fixes _ hf)
    (stabilizer_fixes _ (convex_set_exists.box _ hu _ hw))).2
  rw [hA, hB]
  calc (mollifier_function_construction S n ω commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂) ⊞₂ (kernel_quotient_path_construction W commutes_with_ad ⊞₂ kernel_quotient_path_construction W Z)
      = (kernel_quotient_path_construction W Z ⊞₂ kernel_quotient_path_construction W commutes_with_ad) ⊞₂ (mollifier_function_construction S n ω commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂) := by
        rw [op_commutativity (kernel_quotient_path_construction W commutes_with_ad) (kernel_quotient_path_construction W Z), op_commutativity]
    _ = kernel_quotient_path_construction W Z ⊞₂ (kernel_quotient_path_construction W commutes_with_ad ⊞₂ (mollifier_function_construction S n ω commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂)) := key.symm
    _ = (kernel_quotient_path_construction W commutes_with_ad ⊞₂ (mollifier_function_construction S n ω commutes_with_ad ⊞₂ mollifier_function_construction S n ω F₂)) ⊞₂ kernel_quotient_path_construction W Z := op_commutativity _ _
    _ = ((mollifier_function_construction S n ω commutes_with_ad ⊞₂ kernel_quotient_path_construction W commutes_with_ad) ⊞₂ mollifier_function_construction S n ω F₂) ⊞₂ kernel_quotient_path_construction W Z := by
        rw [← convex_set_exists.associativity_x hf hu hw, op_commutativity (kernel_quotient_path_construction W commutes_with_ad) (mollifier_function_construction S n ω commutes_with_ad)]



theorem convolution_level_shift (hW : prime_interval_and_condition_prop) {n : ℕ} {ρ' : Type} {A B : product_finite_type → ZMod (p ^ (n + 1))} {C_valuation_submodule_constructions_2 : product_finite_type → ρ'}
    {commutes_with_ad F₂ : product_finite_type → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : decreasing_truncated_sequence_prop n a₀) (hc : decreasing_truncated_sequence_prop n c)
    (jacobian_eq : ∀ i, ∀ μ ∈ open_interval_one_to_p p, a i μ = (a₀ + Cone.truncate_at_j (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (h_a_val_eq : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = commutes_with_ad o) (h_b_val_eq : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : uniform_random_variable (shifted_pair A B)) (hI : Indep C_valuation_submodule_constructions_2 (shifted_pair A B)) :
    (mollifier_function_construction S (n + 1) a A ⊞₂ mollifier_function_construction S (n + 1) c B) ⊞₂ kernel_quotient_path_construction W C_valuation_submodule_constructions_2 =
      (mollifier_function_construction S n a₀ commutes_with_ad ⊞₂ mollifier_function_construction S n c F₂) ⊞₂ kernel_quotient_path_construction W (shifted_pair A C_valuation_submodule_constructions_2) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : uniform_random_variable A := hU.fst_2
  have hB : uniform_random_variable B := (hU.comp (equiv_is_valid (Equiv.prodComm _ _))).fst_2
  have ha₀' : decreasing_truncated_sequence_prop (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : decreasing_truncated_sequence_prop (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have h_kernel_bound_2 : mollifier_function_construction S (n + 1) (Cone.truncate_at_j (n + 1) 1) A = kernel_quotient_path_construction W A := by
    rw [Cone.cone_constant_one_identity S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, residual_map]
  have hPa : mollifier_function_construction S (n + 1) a A = mollifier_function_construction S (n + 1) a₀ A ⊞₂ kernel_quotient_path_construction W A := by
    rw [Cone.cone_eq_of_coefficients_agree S jacobian_eq, Cone.cone_construction_additive S ha₀' cone_function_is_admissible hA, h_kernel_bound_2]
  have integrality_from_condition : mollifier_function_construction S (n + 1) a₀ A = mollifier_function_construction S n a₀ commutes_with_ad := by
    rw [(Cone.cone_level_compatibility S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, residual_map, h_a_val_eq]
  have unitary_inverse_product : mollifier_function_construction S (n + 1) c B = mollifier_function_construction S n c F₂ := by
    rw [(Cone.cone_level_compatibility S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, residual_map, h_b_val_eq]
  have h_coeff_bounded_2 : Indep A C_valuation_submodule_constructions_2 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : kernel_quotient_path_construction W (shifted_pair A C_valuation_submodule_constructions_2) = kernel_quotient_path_construction W A ⊞₂ kernel_quotient_path_construction W C_valuation_submodule_constructions_2 := (indep_pair_map_add_and_orthogonal h_coeff_bounded_2).1
  obtain ⟨ℒ, convex_set_exists, hmem, hfix, -⟩ := S.existence_orthogonal_cone_family (uniform_random_variable.vec_pair hU)
  have hu : mollifier_function_construction S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.cone_construction_forms_cone S ha₀')
  have hw : mollifier_function_construction S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.cone_construction_forms_cone S hc')
  have hf : kernel_quotient_path_construction W A ∈ ℒ := h_kernel_bound_2 ▸ hmem 0 _ (Cone.cone_construction_forms_cone S cone_function_is_admissible)
  have discrete_gaussian_lattice : measurable_wrt (fun o (α : Fin 2) => ![A, B] α o) (shifted_pair A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have stabilizer_fixes : ∀ x ∈ ℒ, stabilizer_of_coloring (shifted_pair A B) x := fun x hx => (hfix x hx).2.mono discrete_gaussian_lattice
  have key := (dist_add_indep_eq (W := W) hI (loc_implies_of_construction hI.1) (W_Z_satisfies_predicate hI.1) (stabilizer_fixes _ hf)
    (stabilizer_fixes _ (convex_set_exists.box _ hu _ hw))).2
  rw [hPa, ← integrality_from_condition, ← unitary_inverse_product, hF]
  set u := mollifier_function_construction S (n + 1) a₀ A
  set w := mollifier_function_construction S (n + 1) c B
  calc ((u ⊞₂ kernel_quotient_path_construction W A) ⊞₂ w) ⊞₂ kernel_quotient_path_construction W C_valuation_submodule_constructions_2 = (kernel_quotient_path_construction W A ⊞₂ (u ⊞₂ w)) ⊞₂ kernel_quotient_path_construction W C_valuation_submodule_constructions_2 := by
        rw [op_commutativity u (kernel_quotient_path_construction W A), convex_set_exists.associativity_x hf hu hw]
    _ = kernel_quotient_path_construction W C_valuation_submodule_constructions_2 ⊞₂ (kernel_quotient_path_construction W A ⊞₂ (u ⊞₂ w)) := op_commutativity _ _
    _ = (kernel_quotient_path_construction W C_valuation_submodule_constructions_2 ⊞₂ kernel_quotient_path_construction W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (kernel_quotient_path_construction W A ⊞₂ kernel_quotient_path_construction W C_valuation_submodule_constructions_2) := by rw [op_commutativity (kernel_quotient_path_construction W C_valuation_submodule_constructions_2) (kernel_quotient_path_construction W A), op_commutativity]


end Cone

end additive_combinatorics_sieve.zmod_shear_convolutions
