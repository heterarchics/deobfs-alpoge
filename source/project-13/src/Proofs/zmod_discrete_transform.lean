import Proofs.teichmuller_frobenius_bounds

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace zmod_lift_discrete_transform

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def bool_selector_matrix {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem convolution_equals_discrete_transform {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → product_finite_type → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((bool_selector_matrix a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        bool_indexed_family_zmod (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [bool_selector_matrix, bool_indexed_family_zmod]

omit [NeZero p] in
theorem matrix_factorization_via_discrete_transform {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : witt_vector_over_Zp p)
    (w : Matrix Unit A (witt_vector_over_Zp p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    embedding_matrix y * (bool_selector_matrix a b).map (Int.cast : ℤ → witt_vector_over_Zp p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, embedding_matrix, bool_selector_matrix, hab, ha]
  · by_cases diophantine_approximation_property_holds_integral_extension_auto : k = b
    · subst diophantine_approximation_property_holds_integral_extension_auto
      simp [Matrix.mul_apply, embedding_matrix, bool_selector_matrix, hka, hb]
    · simp [Matrix.mul_apply, embedding_matrix, bool_selector_matrix, hka, diophantine_approximation_property_holds_integral_extension_auto, h0 k hka diophantine_approximation_property_holds_integral_extension_auto]

omit [NeZero p] in
theorem of_witt_vector_fundamentals_2 (y : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [embedding_matrix] using congrFun h0 false

omit [Fact p.Prime] in
theorem invertibility_of_discrete_transform {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → product_finite_type → ZMod (p ^ n)}
    (morphism_evaluation_at_points : uniform_random_variable fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : uniform_random_variable fun ω β =>
                                   bool_indexed_family_zmod (Z a) (Z b) 0 β ω := by
  have h := morphism_evaluation_at_points.comp (probabilistic_independence_bounds.surj_hom_preserves_independence (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [bool_indexed_family_zmod]

def zmod_lift_pair (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem zmod_lift_pair_val_bound {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have boolean_component_weight : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ boolean_component_weight
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem zmod_lift_pair_val_eq {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zmod_lift_pair o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zmod_lift_pair, ZMod.val_natCast, Nat.mod_eq_of_lt (zmod_lift_pair_val_bound h x v)]

theorem chinese_remainder_style_bijection {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun a2_2 : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        zmod_lift_pair o m a2_2.1 a2_2.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [zmod_lift_pair_val_eq h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem left_projection_of_bijection {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    probabilistic_independence_bounds.subgroup_map p (o + 1) (zmod_lift_pair o m x v) = x := by
  rw [probabilistic_independence_bounds.subgroup_map, zmod_lift_pair_val_eq h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def dependent_function_via_bijection (p o m : ℕ) : product_finite_type → ZMod (p ^ (m + 1)) := fun ω =>
  zmod_lift_pair o m (probabilistic_independence_bounds.single_entry_row (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem depends_on_two_projections (o m : ℕ) :
    DependsOn (dependent_function_via_bijection p o m) (({probabilistic_independence_bounds.index_shift_fn (p ^ (o + 1)) 0, probabilistic_independence_bounds.index_shift_fn (p ^ (m + 1)) 2} :
        Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun x y e => by
    simp only [dependent_function_via_bijection, probabilistic_independence_bounds.single_entry_row]
    rw [e _ (by simp), e _ (by simp)]

theorem ghost_depends_on_ghost (q l : ℕ) :
    DependsOn (probabilistic_independence_bounds.single_entry_row q l) (({probabilistic_independence_bounds.index_shift_fn q l} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
  fun x y e => by
    simp only [probabilistic_independence_bounds.single_entry_row]
    rw [e _ (by simp)]

theorem image_disjoint {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({probabilistic_independence_bounds.index_shift_fn q l} : Finset pair_index_type_entropy_decomposition_determinant) {probabilistic_independence_bounds.index_shift_fn q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem invertibility_of_dependent_function_transform {o m : ℕ} (h : o ≤ m) :
    uniform_random_variable fun ω b => bool_indexed_family_zmod (dependent_function_via_bijection p o m) (probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have nonunit_shift_preserves_nonunit : ∀ k l : ℕ, uniform_random_variable (probabilistic_independence_bounds.single_entry_row (p ^ (k + 1)) l) := fun k l =>
    (probabilistic_independence_bounds.indep_pi_family_iff.1 (probabilistic_independence_bounds.well_behaved_via_embedding (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have h_height_bound_9 : uniform_random_variable (probabilistic_independence_bounds.shifted_pair (probabilistic_independence_bounds.single_entry_row (p ^ (o + 1)) 0)
      (probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 2)) :=
    probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨nonunit_shift_preserves_nonunit o 0, nonunit_shift_preserves_nonunit m 2,
      probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds (ghost_depends_on_ghost _ _) (ghost_depends_on_ghost _ _)
          (image_disjoint (by decide))⟩
  have cubic_diophantine_bound_for_helper_fn : uniform_random_variable (probabilistic_independence_bounds.shifted_pair (probabilistic_independence_bounds.shifted_pair (probabilistic_independence_bounds.single_entry_row (p ^ (o + 1)) 0)
      (probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 2))
      (probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 1)) :=
    probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_height_bound_9, nonunit_shift_preserves_nonunit m 1, probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds
      (probabilistic_independence_bounds.independent_family_measure.depends_on_pair_union (ghost_depends_on_ghost _ _) (ghost_depends_on_ghost _ _))
          (ghost_depends_on_ghost _ _)
      (Finset.disjoint_union_left.2 ⟨image_disjoint (by decide), image_disjoint (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (chinese_remainder_style_bijection h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (cubic_diophantine_bound_for_helper_fn.comp (probabilistic_independence_bounds.surj_hom_preserves_independence φ hφ)).comp (probabilistic_independence_bounds.equiv_preserves_independence_probabilistic_independence_bounds e)
  convert hu using 1
  funext ω b
  cases b <;> simp [bool_indexed_family_zmod, dependent_function_via_bijection, φ, e]

end zmod_lift_discrete_transform

open zmod_lift_discrete_transform in
theorem teichmuller_evaluation_implies_final_property : zmod_lift_discrete_transform := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ index_map_x hξ neg_varpi_le_xi A _ _ Z w morphism_evaluation_at_points _ h_extra_12
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := h_extra_12
  set y := (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have generic_point_eq := matrix_factorization_via_discrete_transform hab y w ha hb h0
  have hV : uniform_random_variable fun ω β => bool_indexed_family_zmod (Z a) (Z b) 0 β ω := invertibility_of_discrete_transform morphism_evaluation_at_points hab
  have hz_property : uniform_random_variable fun ω α => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω) :=
      teichmuller_lift_preserves_independence morphism_evaluation_at_points (k := fun _ => o + 1) fun _ => hm
  have hVr : uniform_random_variable fun ω β => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod (Z a) (Z b) 0 β ω) :=
    teichmuller_lift_preserves_independence hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (bool_indexed_family_zmod (Z a) (Z b) 0) (embedding_matrix y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (bool_selector_matrix a b) (embedding_matrix y) (Pi.single ((), ⟨o, ho⟩) 1) morphism_evaluation_at_points
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (convolution_equals_discrete_transform Z a b) β) ω)
          (of_witt_vector_fundamentals_2 y)
    rw [convolution_equals_discrete_transform, generic_point_eq] at e
    exact e.symm
  have e2 : index_map_x (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      index_map_x (fun β ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod (Z a) (Z b) 0 β ω)) (embedding_matrix y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : bool_indexed_family_zmod (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z a ω))
        (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z b ω)) 0 =
        fun β ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [bool_indexed_family_zmod]
    have e := neg_varpi_le_xi.2.pull (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) (bool_selector_matrix a b) (embedding_matrix y)
      (Pi.single ((), Fin.last o) 1) hz_property
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (convolution_equals_discrete_transform (fun α ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (of_witt_vector_fundamentals_2 y)
    rw [convolution_equals_discrete_transform, generic_point_eq, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pair_zero_eq_encode_decode_state : teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) = probabilistic_independence_bounds.single_entry_row (p ^ (o + 1)) 0 := probabilistic_independence_bounds.eval_single_basis ι 0
  have f1 : teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) = probabilistic_independence_bounds.single_entry_row (p ^ (m + 1)) 1 := probabilistic_independence_bounds.eval_single_basis ι 1
  have H2 : uniform_random_variable fun ω β => bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β ω := by
    rw [f1]
    exact invertibility_of_dependent_function_transform hom
  obtain ⟨g, hg⟩ := probabilistic_independence_bounds.conj' H2.1 hV.1 (probabilistic_independence_bounds.independent_family_measure.sigma_finite_independence_unique H2 hV)
  have back : ∀ β ω, bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β (g.1.symm ω) =
      bool_indexed_family_zmod (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (dependent_function_via_bijection p o m ω)) = teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) := by
    funext ω
    rw [pair_zero_eq_encode_decode_state]
    exact left_projection_of_bijection hom _ _
  have h_exists_depends_on : ∃ I : Finset pair_index_type_entropy_decomposition_determinant, combined_selection p m ι 1 ∉ I ∧ DependsOn (dependent_function_via_bijection p o m) (I : Set pair_index_type_entropy_decomposition_determinant) :=
    by
    refine ⟨_, fun hmem => ?_, depends_on_two_projections o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have analytic_action_data : uniform_random_variable fun ω β => probabilistic_independence_bounds.subgroup_map p (o + 1)
      (bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β ω) :=
    teichmuller_lift_preserves_independence H2 (k := fun _ => o + 1) fun _ => hm
  have q_bracket_bound := hξ.2.r_equivariance_under_sl2z (bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0) (embedding_matrix y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (of_witt_vector_fundamentals_2 y)
  have pm_identity := neg_varpi_le_xi.2.r_equivariance_under_sl2z (fun β ω => probabilistic_independence_bounds.subgroup_map p (o + 1)
      (bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β ω))
    (embedding_matrix y) (Pi.single ((), Fin.last o) 1) g analytic_action_data (of_witt_vector_fundamentals_2 y)
  have v1 : (fun β => loc_rename g (bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β)) =
      bool_indexed_family_zmod (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => loc_rename g fun ω => probabilistic_independence_bounds.subgroup_map p (o + 1)
      (bool_indexed_family_zmod (dependent_function_via_bijection p o m) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)) 0 β ω)) =
      fun β ω => probabilistic_independence_bounds.subgroup_map p (o + 1) (bool_indexed_family_zmod (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (probabilistic_independence_bounds.subgroup_map p (o + 1)) (back β ω)
  rw [v1] at q_bracket_bound
  rw [v2] at pm_identity
  refine (pm_identity.symm.trans ?_).trans q_bracket_bound
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ index_map_x ι
      (dependent_function_via_bijection p o m) c t hξ neg_varpi_le_xi H1 h_exists_depends_on H2)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
