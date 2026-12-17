import Proofs.action_invariance_transfer
import Proofs.power_series_integral_closure
import Proofs.integral_power_series

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation MvPowerSeries IsLocalRing
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {A : Subgroup T.G} {x y : T.X} {g : T.G} {p : ℕ} {f : T.R} {a b : ℂ}
  {I : separating_model_data m} {τ : root_system_parameters T} {σ : Type} {F : MvPowerSeries σ ℂ} {v : T.R →+ ℂ}

theorem pair_shift {A κ L : Type} [CommRing A] [Field κ] [Field L] (r : A →+* κ) (h : ∀ b, ∃ a a', b = r a / r a') (t : A →+* L)
    (z : ∀ a, r a = 0 ↔ t a = 0) : ∃ θ : κ →+* L, ∀ a, θ (r a) = t a := by
  let _ := r.kerLift.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective _ κ).2 r.kerLift_injective
  have := IsFractionRing.of_field (A ⧸ RingHom.ker r) κ fun b => (h b).elim fun a ⟨a', e⟩ => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ a', e⟩
  exact ⟨_, fun a => IsFractionRing.lift_algebraMap (K := κ) (RingHom.lift_injective_of_ker_le_ideal (RingHom.ker r)
    (fun a => (z a).1) fun a => (z a).2) (Ideal.Quotient.mk _ a)⟩
theorem residue_field_of_alg_closed_is_alg_closed_transfer_structure_and_integral_closure {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (ResidueField O) := .of_exists_root _ fun f u i => by
  obtain ⟨g, rfl, d, q⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective residue_surjective f) u
  obtain ⟨x, e⟩ := IsAlgClosed.exists_aeval_eq_zero K g (d.trans_ne (Polynomial.degree_pos_of_irreducible i).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨g, q, e⟩)
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ (IsFractionRing.injective O K)] at e
  exact ⟨_, (Polynomial.eval_map_apply _ y).trans ((congrArg _ e).trans (map_zero _))⟩
variable (V)
abbrev height_pi_product := V.comap (algebraMap algebraic_closure_Q_in_C ℂ)
abbrev real_inner_product_compatibility := ResidueField (height_pi_product V)
def eval_nonvanishing : height_pi_product V →+* ℂ := (algebraMap algebraic_closure_Q_in_C ℂ).comp (height_pi_product V).subtype
def truncated_composition_in_kernel (a : ℂ) : real_inner_product_compatibility V := if h : a ∈ V ∧ a ∈ algebraic_closure_Q_in_C then residue _ ⟨⟨a, h.2⟩, h.1⟩ else 0
def forall_D_c_t_R (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map (eval_nonvanishing V)).range
instance : IsAlgClosed (real_inner_product_compatibility V) := have := IsAlgClosure.isAlgClosed ℚ (K := algebraic_closure_Q_in_C); residue_field_of_alg_closed_is_alg_closed_transfer_structure_and_integral_closure _
variable {V}
theorem residue_map_agrees_on_valuation_ring (w : height_pi_product V) : truncated_composition_in_kernel V (eval_nonvanishing V w) = residue _ w := dif_pos ⟨w.2, w.1.2⟩
theorem mem_valuation_ring_iff_transfer_structure_and_integral_closure : a ∈ (eval_nonvanishing V).range ↔ a ∈ V ∧ a ∈ algebraic_closure_Q_in_C := ⟨fun ⟨w, e⟩ => e ▸ ⟨w.2, w.1.2⟩, fun h => ⟨⟨⟨a, h.2⟩, h.1⟩, rfl⟩⟩
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (w : height_pi_product V) : residue _ w = 0 ↔ V.valuation (eval_nonvanishing V w) < 1 :=
  (residue_eq_zero_iff w).trans (((height_pi_product V).valuation_lt_one_iff w).trans (by rw [cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one]; rfl))
theorem reduction_eq_zero_iff (h : a ∈ (eval_nonvanishing V).range) : truncated_composition_in_kernel V a = 0 ↔ V.valuation a < 1 := by obtain ⟨w, rfl⟩ := h; rw [residue_map_agrees_on_valuation_ring, residue_zero_iff_valuation_lt_one_etale_ring_hom]
theorem rel_implies (h : a ∈ (eval_nonvanishing V).range) (k : b ∈ (eval_nonvanishing V).range) : truncated_composition_in_kernel V a = truncated_composition_in_kernel V b ↔ V.valuation (a - b) < 1 := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨w', rfl⟩ := k
  rw [residue_map_agrees_on_valuation_ring, residue_map_agrees_on_valuation_ring, ← map_sub, ← residue_zero_iff_valuation_lt_one_etale_ring_hom, map_sub, sub_eq_zero]
theorem residue_field_char_p_transfer_structure_and_integral_closure [Fact p.Prime] (l : V.valuation p < 1) : ∃ _ : Algebra (ZMod p) (real_inner_product_compatibility V), Algebra.IsAlgebraic (ZMod p) (real_inner_product_compatibility V) := by
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue (height_pi_product V)) p).symm.trans ((residue_zero_iff_valuation_lt_one_etale_ring_hom _).2 (by rwa [map_natCast])))
  let _ := ZMod.algebra (real_inner_product_compatibility V) p
  refine ⟨_, ⟨fun b => ?_⟩⟩
  obtain ⟨w, rfl⟩ := residue_surjective b
  obtain ⟨f, z, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 w.1.2)
  refine ⟨f.primPart.map (algebraMap ℤ _), fun o => (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_unit (f.isPrimitive_primPart _
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
      ((Polynomial.coeff_map (algebraMap ℤ (ZMod p)) i).symm.trans (by rw [o]; rfl)))), ?_⟩
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ZMod p) (A := real_inner_product_compatibility V) (RingHom.ext_int _ _)
  rw [Polynomial.aeval_map_algebraMap]
  refine (Polynomial.aeval_algHom_apply (residue (height_pi_product V)).toIntAlgHom w _).trans ((residue_zero_iff_valuation_lt_one_etale_ring_hom _).2 ?_)
  exact (congrArg _ ((Polynomial.aeval_algHom_apply (eval_nonvanishing V).toIntAlgHom w _).symm.trans
    (Polynomial.aeval_primPart_eq_zero z e))).trans_lt ((map_zero _).trans_lt zero_lt_one)
theorem basis_matrices {R : Type} [CommRing R] (φ : R →+* ℂ) (h : ∀ a, φ a ∈ (eval_nonvanishing V).range) : ∃ t : R →+* real_inner_product_compatibility V, ∀ a, t a = truncated_composition_in_kernel V (φ a) :=
  (bounded_factorial_instance (eval_nonvanishing V) (Subtype.val_injective.comp Subtype.val_injective) φ).elim fun e q => ⟨(residue _).comp (e.comp ((RingHom.id R).codRestrict _ h)),
    fun a => (residue_map_agrees_on_valuation_ring _).symm.trans (congrArg _ (q ⟨a, h a⟩))⟩
theorem mem_power_series_valuation_subring_iff : F ∈ forall_D_c_t_R V σ ↔ ∀ μ, coeff μ F ∈ (eval_nonvanishing V).range :=
  ⟨fun ⟨G, e⟩ μ => ⟨coeff μ G, congrArg (coeff μ) e⟩, fun h => ⟨fun μ => (h μ).choose, MvPowerSeries.ext fun μ => (h μ).choose_spec⟩⟩
theorem exists_power_series_residue_hom : ∃ t : forall_D_c_t_R V σ →+* MvPowerSeries σ (real_inner_product_compatibility V), ∀ F μ, coeff μ (t F) = truncated_composition_in_kernel V (coeff μ F.1) :=
  (bounded_factorial_instance (map (σ := σ) (eval_nonvanishing V)) (fun _ _ e => MvPowerSeries.ext fun μ => Subtype.ext (Subtype.ext (congrArg (coeff μ) e))) (.id _)).elim
    fun e q => ⟨(map (residue _)).comp e, fun F μ => (residue_map_agrees_on_valuation_ring _).symm.trans (congrArg (truncated_composition_in_kernel V <| coeff μ ·) (q F))⟩
def real_span_lie : forall_D_c_t_R V σ →+* MvPowerSeries σ (real_inner_product_compatibility V) := exists_power_series_residue_hom.choose
theorem coeff_map_eq_valued_coeff (F : forall_D_c_t_R V σ) (μ : σ →₀ ℕ) : coeff μ (real_span_lie F) = truncated_composition_in_kernel V (coeff μ F.1) := exists_power_series_residue_hom.choose_spec F μ
theorem mapped_series_eq_zero_iff (F : forall_D_c_t_R V σ) : real_span_lie F = 0 ↔ theta_function_properties_trace_identities_and_valuation_bounds V F.1 := MvPowerSeries.ext_iff.trans (forall_congr' fun μ => by
  rw [coeff_map_eq_valued_coeff, map_zero, reduction_eq_zero_iff (mem_power_series_valuation_subring_iff.1 F.2 μ)])
theorem tau_f_in_valuation_ring (existence_of_torsion_free_subalgebra : coefficient_integrality_and_semilinear) (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V y I τ) (r : m.rational_point_def algebraic_closure_Q_in_C y) (h : lifting_data_pade_approximation_main V (τ f)) : τ f ∈ forall_D_c_t_R V _ :=
  mem_power_series_valuation_subring_iff.2 fun μ => mem_valuation_ring_iff_transfer_structure_and_integral_closure.2 ⟨h μ, (existence_of_torsion_free_subalgebra T m V p G y I τ c).1 r f μ⟩
theorem ev_f_in_range (r : m.rational_point_def algebraic_closure_Q_in_C y) (h : T.ev y f ∈ V) : T.ev y f ∈ (eval_nonvanishing V).range := mem_valuation_ring_iff_transfer_structure_and_integral_closure.2 ⟨h, mem_algebraicClosure_iff.2 (main_structure_graded_algebra_evaluation_complex.ev_is_algebraic_dense_approximation_module_transfer r f)⟩
theorem homogeneous_in_weights {t : ℂˣ} (u : V.valuation t.1 = 1) (h : m.triplet_structure V y) : m.triplet_structure V (t • y) :=
  ⟨fun i => (show T.ev (t • y) (m.z i) = t.1 ^ 1 * T.ev y (m.z i) from m.integer_matrix_one i t y).symm ▸
    mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i), h.2.imp fun c q => ⟨q.1, by
    rw [show T.ev (t • y) _ = _ from m.degree_valuation_property c t y, map_mul, map_pow, u, one_pow, one_mul, q.2]⟩⟩
theorem valuation_mul_lt_one_of_le_lt_valuation_group_identities (h : V.valuation a < 1) (k : b ∈ V) : V.valuation (a * b) < 1 :=
  (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt h)
theorem rho_equivariance {s : ℂˣ} {Φ : fixed_weight_structure T} (h : rho_structure s g Φ) (a : T.G) (f : T.R) : Φ (T.ρ a f) = T.ρ (g⁻¹ * a * g) (Φ f) := ev_eq_implies_f_eq_f fun x => by
  rw [h, rho_ev_commute, rho_ev_commute, h, T.mapped_G_satisfies_condition, ← mul_smul, ← mul_smul g, show g * (g⁻¹ * a * g)⁻¹ = a⁻¹ * g by group]
theorem ring_hom_compatibility_transfer_structure_and_integral_closure {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s Φ φ} (h : polynomial_function_family p s g Φ r r φ) (c : bounded_spectrum_degree m V y I τ) (q : m.triplet_structure V (s • g • y)) :
    ultraproduct_valuation_hierarchy Φ r r φ τ := h.reg 1 (one_mem _) 1 (one_mem _) Φ y I τ (by simpa using h.pb) c (by simpa using q)

theorem bound_witness (h : f ∈ T.span_implies A) (γ : m.Γ) : T.ρ (QuotientGroup.mk γ : m.quotient_Galois_by_subgroup A).out.1 f = T.ρ γ.1 f := by
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) γ
  rw [e, Subgroup.coe_mul, rho_mul_graded_algebra_evaluation_complex, h a.1.1 a.2]
theorem dim_implies_structural_property [Fintype (m.quotient_Galois_by_subgroup A)] (h : f ∈ T.span_implies A) : ∑ q : m.quotient_Galois_by_subgroup A, T.ρ q.out.1 f ∈ T.span_implies m.Γ ∧ ∏ q : m.quotient_Galois_by_subgroup A, T.ρ q.out.1 f ∈ T.span_implies m.Γ := by
  have k : ∀ (γ : m.Γ) (q : m.quotient_Galois_by_subgroup A), T.ρ γ.1 (T.ρ q.out.1 f) = T.ρ (γ • q).out.1 f := fun γ q => by
    rw [← MulAction.Quotient.mk_smul_out, bound_witness h, ← rho_mul_graded_algebra_evaluation_complex]; rfl
  exact ⟨fun γ a => (map_sum _ _ _).trans (Fintype.sum_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩)),
    fun γ a => (map_prod _ _ _).trans (Fintype.prod_equiv (MulAction.toPerm (⟨γ, a⟩ : m.Γ)) _ _ (k ⟨γ, a⟩))⟩
theorem existence_unit_valuation_one (G : hypothesis_structure_nonzero_weights m V p) (l : OpSubgroupStructure m A) (e : m.frame_structure_pade_approximation_main V A) (h : m.triplet_structure V y) (r : m.rational_point_def algebraic_closure_Q_in_C y) : ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧
    ∀ γ ∈ m.Γ, γ ∉ A → V.valuation (T.ev y (T.ρ γ u)) < 1 := by
  obtain ⟨_, _, _, -, h_mu_property⟩ := G.2
  have := m.quotient_Galois_finite l.1
  have := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  choose u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun q : m.quotient_Galois_by_subgroup A => show ∃ u ∈ m.B V A, V.valuation (T.ev y u) = 1 ∧ (q.out.1 ∉ A → T.ev y (T.ρ q.out.1 u) = 0) from
    (em (q.out.1 ∈ A)).elim (fun a => ⟨1, one_mem _, by simp, absurd a⟩) fun a => by
      have s := h.smul (inv_mem q.out.2)
      obtain ⟨f, b⟩ := not_forall.1 fun c => a (inv_mem_iff.1 (h_mu_property.of_card_le_r G.1 l.1 l.2.1 e (inv_mem q.out.2) (relation_M_symmetric ⟨h, s, c⟩)))
      obtain ⟨b, c⟩ := Classical.not_imp.1 b
      obtain ⟨w, d⟩ := ev_f_in_range (is_rat_int_smul r _) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation s.1 b)
      have k : ∀ x, T.ev x (f - algebraMap algebraic_closure_Q_in_C T.R w.1) = T.ev x f - T.ev (q.out.1⁻¹ • y) f := fun x => by
        rw [map_sub, AlgHom.commutes, ← d]; rfl
      exact ⟨_, sub_mem b (m.integral_closure_top_le_B l.2.1 (m.coeq_mem_span w.2)), (k y).symm ▸ ((V.valuation_le_one_iff _).2
        (sub_mem (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation h.1 b) (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation s.1 b))).eq_of_not_lt c, fun _ => by rw [rho_ev_commute, k, sub_self]⟩
  refine ⟨∏ q, u q, prod_mem fun q _ => u1 q, by simp only [map_prod, double_submodule_via_product, Finset.prod_const_one], fun γ a b => ?_⟩
  rw [map_prod, map_prod, Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk ⟨γ, a⟩)) ((congrArg _ (bound_witness (m.mem_B_iff_mem_Galois_and_integral.1 (u1 _)).1
    ⟨γ, a⟩).symm).trans (triple_product_of_t_minus_one_is_zero _ fun c => b ((A.mul_mem_cancel_left (inv_mem c)).1 
      ((QuotientGroup.eq (s := A.subgroupOf m.Γ) (b := ⟨γ, a⟩)).1 (QuotientGroup.out_eq' _))))), map_zero]
  exact zero_lt_one
theorem linear_dependence_low_rel_index (G : hypothesis_structure_nonzero_weights m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (u : ι → T.R) (h : ∀ i, u i ∈ T.span_implies A)
    (l : A.relIndex m.Γ < Fintype.card ι) : ∃ c : ι → m.A V ⊤, ∑ i, (c i).1 * u i = 0 ∧ ∃ i, c i ∉ m.closure_transfer_across_spans V ⊤ := by
  obtain ⟨_, _, _, -, h_mu_property⟩ := G.2
  have := m.quotient_Galois_finite o
  have := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  obtain ⟨c, e, i, z⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent T.R fun i (q : m.quotient_Galois_by_subgroup A) => T.ρ q.out.1 (u i) =>
    l.not_ge (q.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨B, bound_iterated, k_leq_R_bound⟩ := m.congruence_subset c
  have := m.quotient_Galois_finite bound_iterated.op
  have := Fintype.ofFinite (m.quotient_Galois_by_subgroup B)
  obtain ⟨n, q⟩ := Finset.dvd_prod_of_mem (fun q : m.quotient_Galois_by_subgroup B => T.ρ q.out.1 (c i)) (Finset.mem_univ (QuotientGroup.mk 1))
  have n1 := (dim_implies_structural_property (m := m) (k_leq_R_bound i)).2
  have n0 : c i * n ≠ 0 := by
    simpa [bound_witness (k_leq_R_bound i)] using q.symm.trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero_iff _ (T.ρ _).injective).2 z)
  rw [q, bound_witness (k_leq_R_bound i), OneMemClass.coe_one, map_one, AlgEquiv.one_apply] at n1
  have shift_two : n ∈ T.span_implies B := fun γ a => mul_left_cancel₀ z (by rw [← n1 γ (bound_iterated.le a), map_mul, k_leq_R_bound i γ a])
  choose s t t1 t2 using fun j => h_mu_property.matrix_content (dim_implies_structural_property (m := m) ((symplectic_structure B).mul_mem (k_leq_R_bound j) shift_two)).1
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, k⟩ := Finite.exists_max fun j => V.valuation (s j).1
  have s0 : (s j).1 ≠ 0 := fun o => by
    have := t2 i
    rw [show s i = 0 from Subtype.ext (V.valuation.zero_iff.1 (le_zero_iff.1 ((k i).trans_eq (by rw [o, map_zero])))), zero_smul,
      Finset.sum_congr rfl fun q _ => n1 _ q.out.2, Finset.sum_const, nsmul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) n0 this
  have s1 : s j ≠ 0 := fun o => s0 (congrArg Subtype.val o)
  refine ⟨fun i => ⟨_, m.coeq_mem_span (c := s i / s j) ((V.valuation_le_one_iff _).1 ((map_div₀ V.valuation (s i).1 (s j).1).trans_le
    (div_le_one_of_le₀ (k i) zero_le')))⟩ * t i, ?_, j, fun o => t1 j (Set.mem_of_eq_of_mem (Subtype.ext (by simp [div_self s1])) o)⟩
  simp only [Subring.coe_mul, ← Algebra.smul_def, div_eq_inv_mul, mul_smul, ← t2, smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun q _ => ?_, smul_zero]
  have := congrArg (T.ρ q.out.1 <| n * · (QuotientGroup.mk q.out⁻¹)) e
  simp only [Finset.sum_apply, Pi.smul_apply, bound_witness (h _), smul_eq_mul, Finset.mul_sum, map_sum, map_mul, Subgroup.coe_inv, rho_inv,
    Pi.zero_apply, mul_zero, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring).trans this

theorem main_result_step_two {R : Type} [CommRing R] (i : σ) (F G : MvPowerSeries σ R) : coeff (.single i 1) (F * G) =
    constantCoeff F * coeff (.single i 1) G + constantCoeff G * coeff (.single i 1) F := by
  simpa [← coeff_zero_eq_constantCoeff_apply (pderiv i _), coeff_pderiv, -Derivation.leibniz] using
    congrArg constantCoeff ((pderiv i).leibniz F G)
theorem embed_inr_to_complex {R : Type} [CommRing R] (i j : σ) (a : R) : coeff (.single i 1) (C a + X j) = if i = j then 1 else 0 := by
  simp [coeff_C, coeff_X, Finsupp.single_left_inj]
variable (y v) in
def subspace_data_structure : Prop := (∀ f g, v (f * g) = T.ev y f * v g + T.ev y g * v f) ∧ ∀ a, v (algebraMap algebraic_closure_Q_in_C T.R a) = 0
variable (τ) in
def trace_sequence (ξ : Fin (T.n + 1) → ℂ) : T.R →+ ℂ := .mk' (fun f => ∑ b, ξ b * coeff (.single b 1) (τ f)) fun f g => by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
theorem tau_linear_combination_via_coeff (ξ : Fin (T.n + 1) → ℂ) (f : T.R) : trace_sequence τ ξ f = ∑ b, ξ b * coeff (.single b 1) (τ f) := rfl
theorem interpolation_property_and_basis_evaluation (h : tau_condition m y I τ) (ξ : Fin (T.n + 1) → ℂ) : subspace_data_structure y (trace_sequence τ ξ) ∧ ∀ b, trace_sequence τ ξ (m.z (I b)) = ξ b := by
  refine ⟨⟨fun f g => ?_, fun a => (tau_linear_combination_via_coeff ξ _).trans (Finset.sum_eq_zero fun b _ => by
    rw [AlgHom.commutes, algebra_map_mv_power_series_eq_C, coeff_C, if_neg (by simp), mul_zero])⟩, fun b => ?_⟩
  · simp only [tau_linear_combination_via_coeff, map_mul, main_result_step_two, h.1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp only [tau_linear_combination_via_coeff, h.2, embed_inr_to_complex]
    simp
theorem subspace_data_structure.comp (h : subspace_data_structure y v) (Φ : fixed_weight_structure T) (e : ∀ f, T.ev y (Φ f) = T.ev x f) : subspace_data_structure x (v.comp Φ) :=
  ⟨fun f g => (congrArg v (map_mul Φ f g)).trans (by rw [h.1, e, e]; rfl), fun a => (congrArg v (Φ.commutes a)).trans (h.2 a)⟩
theorem shift_deriv (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V y I τ) (h : subspace_data_structure y v) (f : T.R) : v f = ∑ b, v (m.z (I b)) * coeff (.single b 1) (τ f) := by
  obtain ⟨d, e, u⟩ := c.2.1
  obtain ⟨k, k'⟩ := interpolation_property_and_basis_evaluation c.2.2 fun b => v (m.z (I b))
  let _ := Module.compHom ℂ (T.ev y : T.R →+* ℂ)
  obtain ⟨N, q⟩ := (mu_applied_to_base T m V p G d e I ℂ).1 (v - trace_sequence τ fun b => v (m.z (I b))) (fun f g => by
    simp only [AddMonoidHom.sub_apply]
    change _ = T.ev y f * _ + T.ev y g * _
    rw [h.1, k.1]; ring) (fun a => sub_eq_zero.2 ((h.2 a).trans (k.2 a).symm)) (fun b => sub_eq_zero.2 (k' b).symm) f
  exact (sub_eq_zero.1 ((mul_eq_zero.1 (show T.ev y (h_lift_zmod m d I ^ N) * (v f - trace_sequence τ _ f) = 0 from q)).resolve_left
    ((map_pow _ _ _).trans_ne (pow_ne_zero N (kernel_nonzero u).1)))).trans (tau_linear_combination_via_coeff _ f)
theorem interpolation_valuation_bound (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V y I τ) (h : subspace_data_structure y v) (i : lifting_data_pade_approximation_main V (τ f)) : ((∀ b, v (m.z (I b)) ∈ V) → v f ∈ V) ∧
    ((∀ b, V.valuation (v (m.z (I b))) < 1) → V.valuation (v f) < 1) := by
  rw [shift_deriv G c h f]
  exact ⟨fun q => sum_mem fun b _ => mul_mem (q b) (i _), fun q => V.valuation.map_sum_lt one_ne_zero fun b _ => valuation_mul_lt_one_of_le_lt_valuation_group_identities (q b) (i _)⟩

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
