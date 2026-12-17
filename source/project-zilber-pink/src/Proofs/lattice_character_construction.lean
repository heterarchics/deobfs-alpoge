import Proofs.galois_matrix_integrality
import Proofs.integral_extension_automorphism_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition valuation_embedding_lifting
open frobenius_lift_framework (graded_structure)
open algebraic_group_decomposition.differential_order (prod_pow_units diagonal_torus_element_root_group_frobenius)
open matrix_degree_bounded (le_pow_base_bound transpose_2)
open LT.A (fixed_weight_structure)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {H : graded_structure D.n l} {P : sq_matrix D.n ℂ}

theorem p_adic_main_theorem (m : main_structure_graded_algebra_evaluation_complex D 𝔱 H P) : ∃ ρ : fixed_weight_structure →* sq_matrix l ℤ, (∀ σ : fixed_weight_structure, joint_eigenvector H H (P⁻¹ * P.map σ) (ρ σ)) ∧ ∀ σ k, ρ σ k ∈ Set.range H.wt := by
  choose s hs using m.σ.base.1
  choose V hV using fun σ => (m.sj σ).index_map_apply
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have r : ∀ (σ : fixed_weight_structure) k, ∃ j, ∀ V, joint_eigenvector H H (P⁻¹ * P.map σ) V → H.wt j = V k := fun σ k => ((m.sj σ).row (s k)).imp fun j h V w => by
    rw [w _ _ h, hs, single_one_vecMul]; rfl
  have q : ∀ (σ : fixed_weight_structure) V', joint_eigenvector H H (P⁻¹ * P.map σ) V' → V σ = V' := fun σ V' w => funext fun k =>
    let ⟨_, h⟩ := r σ k; (h _ (hV σ)).symm.trans (h _ w)
  refine ⟨⟨⟨V, q 1 1 fun i j h => ?_⟩, fun σ τ => q _ _ fun i j h => ?_⟩, hV, fun σ k => (r σ k).imp fun j h => h _ (hV σ)⟩
  · rw [show P.map (1 : fixed_weight_structure) = P from rfl, nonsing_inv_mul _ u] at h
    rw [vecMul_one, not_not.1 fun z => h (one_apply_ne z)]
  · rw [show P.map (σ * τ : fixed_weight_structure) = (P.map τ).map σ from rfl, ← mul_nonsing_inv_cancel_left P (P.map τ) u, Matrix.map_mul,
      ← mul_assoc, mul_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hV τ a j fun z => right_ne_zero_of_mul h ((congrArg σ z).trans (map_zero σ)), hV σ i a (left_ne_zero_of_mul h), vecMul_vecMul]
theorem exists_units_with_galois_and_divisibility {S : Set (Fin l → ℤ)} (element_of_S_j : S.Finite) (ρ : fixed_weight_structure →* sq_matrix l ℤ) (r : ∀ σ k, ρ σ k ∈ S) (φ : A →+* A) (j : A →+* ℂ) {q : A}
    (c : ∀ w, φ w = w → ∃ m : ℤ, q ∣ w - m) (un : ∀ a b, IsUnit b → q ∣ a - b → IsUnit a) {t : Fin l → A} (amf_construction : ∀ k, φ (t k) = t k)
    (ac : ∀ σ, (ρ σ).map (Int.castRingHom ℂ) *ᵥ ((σ.toRingHom.comp j) ∘ t) = j ∘ t)
    (sp : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → IsUnit (Int.castRingHom A ∘ v ⬝ᵥ t - Int.castRingHom A ∘ v' ⬝ᵥ t)) (ν : Fin l → ℤ) {z : Aˣ}
    (e : φ z = z) : ∃ u : Fin l → Aˣ, (∀ w, φ (prod_pow_units u w) = prod_pow_units u w) ∧ (∀ (σ : fixed_weight_structure) w, σ (j (prod_pow_units u (w ᵥ* ρ σ))) = j (prod_pow_units u w)) ∧
      ∀ w, q ∣ (prod_pow_units u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧ ((∀ σ, (w ᵥ* ρ σ) ⬝ᵥ ν = 0) → prod_pow_units u w = 1) := by
  classical
  let Γ := ρ.toHomUnits.range
  have h_gamma_in_set : ∀ (γ : Γ) k, γ.1.1 k ∈ S := fun ⟨_, σ, h⟩ k => h ▸ r σ k
  have := element_of_S_j.to_subtype
  have : Finite Γ := .of_injective (fun γ k => (⟨_, h_gamma_in_set γ k⟩ : S)) fun a b h =>
    Subtype.ext (Units.ext (funext fun k => congrArg Subtype.val (congrFun h k)))
  have := Fintype.ofFinite Γ
  let rr : fixed_weight_structure →* Γ := ρ.toHomUnits.rangeRestrict
  let ev := Pi.evalRingHom fun _ : Γ => A
  let R : Subring (Γ → A) := (⨅ γ, (φ.comp (ev γ)).eqLocus (ev γ)) ⊓
    ⨅ (σ : fixed_weight_structure) (γ), ((σ.toRingHom.comp j).comp (ev γ)).eqLocus (j.comp (ev (rr σ * γ)))
  have right_mul_end : ∀ β, β ∈ R ↔ (∀ γ, φ (β γ) = β γ) ∧ ∀ (σ : fixed_weight_structure) γ, σ (j (β γ)) = j (β (rr σ * γ)) := fun β => by
    simp only [R, Subring.mem_inf, Subring.mem_iInf]; rfl
  have mv : ∀ {B : Type} [CommRing B] (f : A →+* B) (M : sq_matrix l ℤ) k, f ((M.map (Int.castRingHom A) *ᵥ t) k) =
      (M.map (Int.castRingHom B) *ᵥ (f ∘ t)) k := fun f M k => by simp [mulVec, dotProduct]
  obtain ⟨β, b, bound_iterated, k_leq_R_bound⟩ := coefficient_support_submodule 1 φ R q c (fun β b => ((right_mul_end β).1 b).1) (fun γ g => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h : (1⁻¹ : Γ).1.1 = γ⁻¹.1.1 => g (inv_injective (Subtype.ext (Units.ext h))).symm
    refine ⟨fun γ => (γ⁻¹.1.1.map (Int.castRingHom A) *ᵥ t) k, (right_mul_end _).2 ⟨fun γ => ?_, fun σ γ => ?_⟩, sp _ (h_gamma_in_set _ k) _ (h_gamma_in_set _ k) hk⟩
    · rw [mv, show φ ∘ t = t from funext amf_construction]
    · refine (mv (σ.toRingHom.comp j) _ k).trans ?_
      rw [mv, ← ac σ, mulVec_mulVec, ← Matrix.map_mul, show γ⁻¹ = (rr σ * γ)⁻¹ * rr σ by group]; rfl) e
  obtain ⟨f1, f2⟩ := (right_mul_end β).1 b
  choose U hU using fun γ => show IsUnit (β γ) from if g : γ = 1 then un _ _ z.isUnit (g ▸ bound_iterated) else un _ _ isUnit_one (k_leq_R_bound γ g)
  have wronskian_growth_bound : ∀ w, prod_pow_units (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w = ∏ γ, U γ ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν) := fun w => by
    simp only [← dotProduct_mulVec, ← algebraic_group_decomposition.differential_order.prod_pow_const_eq_dot, prod_pow_units, ← Finset.prod_zpow]; exact Finset.prod_comm
  have mp : ∀ {B : Type} [CommRing B] (f : A →+* B) w, f (prod_pow_units (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w) =
      (∏ γ, Units.map f.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)).1 := fun f w => by
    simp only [wronskian_growth_bound, ← map_zpow, ← map_prod]; rfl
  obtain rfl : (fun γ => (U γ).1) = β := funext hU
  refine ⟨_, fun w => (mp φ w).trans ?_, fun σ w => (mp (σ.toRingHom.comp j) _).trans ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · rw [wronskian_growth_bound]; exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg (· ^ _) (Units.ext (f1 γ)))
  · rw [mp, ← Equiv.prod_comp (Equiv.mulLeft (rr σ)) fun γ => Units.map j.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)]
    exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg₂ (· ^ ·) (Units.ext (f2 σ γ)) (by rw [vecMul_vecMul]; rfl))
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mp, Finset.prod_eq_single 1 (fun γ _ g => by
      rw [show Units.map _ (U γ) = 1 from Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (k_leq_R_bound γ g))), _root_.one_zpow])
      (by simp), show Units.map _ (U 1) = Units.map (Ideal.Quotient.mk _).toMonoidHom z from
        Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 bound_iterated)), ← map_zpow, show w ᵥ* (1 : Γ).1.1 = w from vecMul_one w]
    rfl
  · rw [wronskian_growth_bound]; exact Finset.prod_eq_one fun ⟨_, σ, g⟩ _ => by subst g; exact (congrArg _ (h σ)).trans (zpow_zero _)
theorem commutes_with_ring_hom_valuation_embedding_lifting_3 {N : ℕ} {H : graded_structure N l} (f : A →+* B) (u : Fin l → Aˣ) : (diagonal_torus_element_root_group_frobenius H u).map f = diagonal_torus_element_root_group_frobenius H fun k => Units.map f.toMonoidHom (u k) := by
  rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, diagonal_map (map_zero f)]
  exact congrArg _ (funext fun i => by simp only [prod_pow_units, ← map_zpow, ← map_prod]; rfl)

theorem p_adic_norm_formula (w : loc_global_hypotheses) (product_height : all_data_admit_good_polynomial_valuation_embedding_lifting_2) (pp : galois_fixed_matrix_factorization) (ap : heat_kernel_expansion) : m_def_14 := fun D C g s => by
  obtain ⟨c, c0, ap⟩ := ap D C g s
  have m := product_height D C g
  obtain ⟨c', -, parameterized_level_map⟩ := m.σ.parameterized_level_map
  refine ⟨c + c' + 2, by omega, fun p _ e eg o ν z k frobenius_lift_degree_bound_result => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, val_in_ring_of_int⟩ := ap p e eg (by omega)
  subst eg
  change main_structure_graded_algebra_evaluation_complex D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, index_map_apply, r⟩ := p_adic_main_theorem m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := prime_power_vanishing w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.lift_mul_invariance fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, one_le_y_x, y2, -, h_zero_set_cover⟩ := algebraic_group_decomposition.unit_separated_ring.at_4 (H := e.H₀)
    (parameterized_level_map c' le_rfl _ (factorial_unit_in_local_ring h.hp (by omega) (twisted_discriminant (eq_locus_regularity_and_adic_completeness e.sigma_on_W (w.2 p e.toLoc).2.1.1 h.exists_compl_x).1))).1
  obtain ⟨a, x, embed_single_coord, hx⟩ := val_in_ring_of_int {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).char_zero_cancellation q, (m.sj σ).nonzero_weight_reflects_from_H0 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have action_preserves_C : ∀ f : e.W →+* ℂ, f ∘ x ∈ kernel_zero_submodule e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, property_z_monotone_in_R e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (map_ad_map f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = property_z_monotone_in_R e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := rational_root_bound m.σ (action_preserves_C f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := exists_units_with_galois_and_divisibility (Set.finite_range _) ρ r e.sigma_on_W (option_eval_selector e.toLoc) (fun x => ((trivial_proposition_congruence_adic_lifting w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (map_ad_map e.sigma_on_W x) _ _).symm.trans (by
      rw [show e.sigma_on_W ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (option_eval_selector e.toLoc)) j).trans ((m.sj σ).matrix_eq_entrywise (action_preserves_C _) q)
      rw [index_map_apply σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (option_eval_selector e.toLoc) ∘ x) =
        e.P₀ *ᵥ (option_eval_selector e.toLoc ∘ x) from
        (phi_mul_vec_compat σ.toRingHom e.P₀ (option_eval_selector e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) embed_single_coord.symm).trans (.trans (funext fun i => by
          simp [unit_conjugate, int_to_rat_coe]) embed_single_coord)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (map_ad_map (H := e.H₀) (Subring.subtype _) y) i i
        rw [one_le_y_x, map_apply, diagonal_apply_eq] at this
        rw [local_embedding_injective _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.ad_subtractive_simultaneous_diagonalization_lie, ad_formula_weight_support_and_adic_conditions]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((h_zero_set_cover i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν frobenius_lift_degree_bound_result
  have h_solution_bundle : ∀ v, (P * diagonal_torus_element_root_group_frobenius e.H₀ v * P').map (option_eval_selector e.toLoc) = e.P₀ * (diagonal_torus_element_root_group_frobenius e.H₀ v).map (option_eval_selector e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, sum_bounded_by_next_growth⟩ := pp D p e.w ((P * diagonal_torus_element_root_group_frobenius e.H₀ v * P').map (option_eval_selector e.toLoc)) ((P * diagonal_torus_element_root_group_frobenius e.H₀ v⁻¹ * P').map (option_eval_selector e.toLoc)) D.y₀
    m.tower_one_lower_bound.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [h_solution_bundle, commutes_with_ring_hom_valuation_embedding_lifting_3, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, algebraic_group_decomposition.differential_order.diagonal_is_weyl_group_element, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [h_solution_bundle, h_solution_bundle, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, algebraic_group_decomposition.differential_order.diagonal_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [h_solution_bundle]
      refine conjugate_fixed_by_galois u σ.toRingHom ?_
      rw [diagonal_torus_element_root_group_frobenius, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact inner_product_identity.2 fun i j q => by rw [index_map_apply σ i j q]; exact v2 σ _)
    (by
      have := (m.eval_shift_hom (e.P₀⁻¹ *ᵥ unit_conjugate D.y₀)).1 (by
        rw [pi]; exact L.lie_algebra_galois_descent.2 fun φ => L.toR_mem_span_toR.1 m.tower_one_lower_bound.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [h_solution_bundle, commutes_with_ring_hom_valuation_embedding_lifting_3, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [diagonal_torus_element_root_group_frobenius, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, algebraic_group_decomposition.differential_order.prod_pow_units_at_zero_equals_one, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, sum_bounded_by_next_growth, by rw [t1, h_solution_bundle, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => algebraic_group_decomposition.differential_order.prod_pow_units_single v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (index_map_apply σ)⟩⟩
theorem phi_fixes_construction_units {φ : A →+* A} {u : Fin l → Aˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (prod_pow_units u w) = prod_pow_units u w :=
  congrArg Units.val (algebraic_group_decomposition.differential_order.prod_pow_units_mem_subgroup (S := (Units.map φ.toMonoidHom).eqLocus (.id _)) (fun k => Units.ext (h k)) w)
theorem unit_difference_is_unit {V : ValuationSubring ℂ} {ι : A →+* V} (h : adic_lift_structure p ι) {z : Aˣ} (e : z.1 = 2) {a b : ℤ} (d : a - b ≠ 0)
    (o : 2 ^ (a - b).natAbs < p) : IsUnit ((z ^ a).1 - (z ^ b).1) := by
  wlog g : b ≤ a generalizing a b
  · exact IsUnit.sub_iff.1 (this (a := b) (b := a) (by omega) (by rwa [← Int.natAbs_neg, neg_sub]) (by omega))
  obtain ⟨r, rfl⟩ := Int.le.dest g
  rw [add_sub_cancel_left] at d o
  rw [_root_.zpow_add, Units.val_mul, ← mul_sub_one, zpow_natCast, Units.val_pow_eq_pow_val, e]
  have : (1 : ℤ) < 2 ^ r := one_lt_pow₀ one_lt_two (by omega)
  have o : (2 : ℤ) ^ r < p := by exact_mod_cast o
  exact (Units.isUnit _).mul (by simpa using h.int (m := 2 ^ r - 1) fun t => by have := Int.le_of_dvd (by omega) t; omega)

theorem F_divisibility_and_fixed_point : main_implication_chain_valuation_embedding_lifting := fun w product_height fiber_norm_scaling D C g s => by
  obtain ⟨c, c0, fiber_norm_scaling⟩ := fiber_norm_scaling D C g s
  have m := product_height D C g
  obtain ⟨ν₁, h₁⟩ := algebraic_group_decomposition.gen (fun s : {s : Fin g.s.N × Fin g.s.N // g.H.wt s.1 ≠ g.H.wt s.2} => g.H.wt s.1.1 - g.H.wt s.1.2)
    fun s => sub_ne_zero.2 s.2
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by omega, fun p _ e eg o F etale_and_subring => ?_⟩
  replace fiber_norm_scaling := fiber_norm_scaling p e eg (by omega)
  subst eg
  change main_structure_graded_algebra_evaluation_complex D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := prime_power_vanishing w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), matrix_to_complex e (a * b) = matrix_to_complex e a * matrix_to_complex e b :=
    fun a b => Matrix.map_mul (f := option_eval_selector e.toLoc)
  have q : intertwining_matrix_structure_valuation_embedding_lifting e.H e.H₀ (matrix_to_complex e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, etale_and_subring.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := etale_and_subring.sec
      exact ⟨(e.P₀⁻¹ * matrix_to_complex e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (option_eval_selector e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (kernel_zero_submodule e.H).comap (matrix_to_complex e F).mulVecLin)).2 ?_
        (L.span_rational_characterization.2 (L.lie_algebra_galois_descent.1 ((m.eval_shift_hom x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = unit_conjugate (int_to_rat_coe a)) (etale_and_subring.fr.2.2 a b)⟩
  obtain ⟨V, index_map_apply⟩ := q.index_map_apply
  have one : ∀ k ν (z : e.Wˣ), e.sigma_on_W z = z → ∃ θ v, (∀ k, e.sigma_on_W (v k).1 = v k) ∧ matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ D.y₀ = D.y₀ ∧
      matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (prod_pow_units v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift index_map_apply ν
    obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := fiber_norm_scaling ν z k f
    refine ⟨θ, fun k => prod_pow_units v (V k), fun k => phi_fixes_construction_units a_le_t_minus_invR_times_J_with_Q _, a1, a2, ?_, fun i => by rw [unit_product_matrix_commute, dotProduct_mulVec]; exact (ackermann_bound_by_A _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (le_pow_base_bound θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H₀ v) = _ from commutes_with_ring_hom_valuation_embedding_lifting_3 (option_eval_selector e.toLoc) v, show matrix_to_complex e (diagonal_torus_element_root_group_frobenius e.H fun k => prod_pow_units v (V k)) = _ from commutes_with_ring_hom_valuation_embedding_lifting_3 (option_eval_selector e.toLoc) _,
      index_map_apply.diagonal_torus_element_root_group_frobenius, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [prod_pow_units, map_prod, map_zpow]
  have poly_size_bound : ∀ v, (∀ k, e.sigma_on_W (v k).1 = v k) → diagonal_torus_element_root_group_frobenius e.H v ∈ fixed_torus_set e := fun v f => ⟨algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (commutes_with_ring_hom_valuation_embedding_lifting_3 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ fixed_torus_set e, matroid_structure_entropy_decomposition_determinant_4 D p θ ∧ transpose_2 θ D.y₀ = D.y₀ ∧ matrix_to_complex e F * le_pow_base_bound θ = matrix_to_complex e (t' * F) ∧
      has_relatively_compact_range p k t' (diagonal_torus_element_root_group_frobenius e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ ⟨θ', t', bound_iterated, ⟨d', k_leq_R_bound, card_le_two_pow_T⟩, block_matrix_assembly, le_two_pow_T, poly_struct_invariance⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 bound_iterated.1, by rw [Matrix.map_mul, a1.2, bound_iterated.2]⟩, ⟨_, a2.mul_left k_leq_R_bound, K.mul_integral_extension_automorphism_3 a3 card_le_two_pow_T⟩,
          by rw [hom_composition_action, block_matrix_assembly, a_le_t_minus_invR_times_J_with_Q], by rw [K.mul_integral_extension_automorphism_4, ← Matrix.mul_assoc, ackermann_bound_by_A, cm, Matrix.mul_assoc, le_two_pow_T, ← cm, Matrix.mul_assoc],
          algebraic_group_decomposition.differential_order.diagonal_mul_2 v v' ▸ block_diagonal_map_mul iterate_ack_four_le_ack_six poly_struct_invariance⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, poly_size_bound v a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun i j => by
        rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [prod_pow_units] using ackermann_bound_by_A i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one k (Pi.single r 1) (v r) (by
      simpa [diagonal_torus_element_root_group_frobenius, hi, algebraic_group_decomposition.differential_order.prod_pow_units_single] using congrFun₂ b i i)
    exact ⟨θ, _, poly_size_bound v' a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, diagonal_sub, diagonal_apply, algebraic_group_decomposition.differential_order.prod_pow_const_eq_dot]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (ackermann_bound_by_A i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => prod_pow_units v (e.H.wt i), ⟨a2, a3, etale_and_subring.fr.1, a_le_t_minus_invR_times_J_with_Q.trans (cm _ _), fun i j b => h.lift_mul_invariance fun t => (h.mem _).1 ?_
    ((unit_difference_is_unit h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, algebraic_group_decomposition.differential_order.prod_pow_units_at_zero_equals_one],
    fun i => ⟨i, phi_fixes_construction_units a1 _, rfl⟩⟩, fun i => phi_fixes_construction_units a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (ackermann_bound_by_A i).sub (ackermann_bound_by_A j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
