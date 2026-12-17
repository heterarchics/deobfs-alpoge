import Proofs.smooth_jet_coupling
import Proofs.local_ring_stalk_subring
import Proofs.wronskian_derivation_valuation

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : presentation_data_descent_data_frobenius_lifting k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem nonzero_outside_prime_ideal {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem nu_span_at_zero (D : IdealSheafDataStructure Y₀ Y g d b₀) :
    associated_submodule Y₀ Y g d b₀ 0 = Submodule.span (Y.invert_coordinate 0) (Set.range D.ν) := by
  rw [D.assoc_submodule_eq 0]
  simp [Y.x_zero]

theorem omega_span_at_zero (D : IdealSheafDataStructure Y₀ Y g d b₀) :
    dual_submodule_at_branch Y₀ Y g d b₀ 0 = Submodule.span (Y.invert_coordinate 0) (Set.range D.ω) := by
  rw [D.kaehler_span_eq 0]
  simp [Y.x_zero]

theorem basis_prime_spectrum_localization [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.invert_coordinate 0)) (v : Module.Basis (Fin (n + 1)) K (derivation_with_scalar_type k K)),
      (∀ m, ∃ t : Y.invert_coordinate 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ associated_submodule Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ associated_submodule Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.germ_image_set 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.invert_coordinate 0)
  obtain ⟨z, a, l, hloc⟩ := hS.growth_bound_local_lipschitz 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    witt_basis_construction hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem derivation_in_span_nu [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀)
    (D : IdealSheafDataStructure Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := basis_prime_spectrum_localization hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [nu_span_at_zero D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.invert_coordinate 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (nonzero_outside_prime_ideal ht), one_smul] at h2
  have hE : ((E, 0) : derivation_with_scalar_type k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem omega_faithful [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) (D : IdealSheafDataStructure Y₀ Y g d b₀)
    (w : derivation_with_scalar_type k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := basis_prime_spectrum_localization hS
  have hden : ∀ i m, ∃ s : Y.invert_coordinate 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.invert_coordinate 0 :=
    fun i m => hreg _ (by rw [nu_span_at_zero D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ h_sigma_pow using hden
  have existence_of_differentiable_determinant_function : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (derivation_with_scalar_type k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.invert_coordinate 0 := ∏ i, σ i m
  have h_bilinear_bound_2 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.invert_coordinate 0).val _ _
  have hφ : (S : K) • v.coord m ∈ dual_submodule_at_branch Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ associated_submodule Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.invert_coordinate 0
    intro w' hw'
    rw [nu_span_at_zero D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.invert_coordinate 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (h_sigma_pow i m)
  have h_phi_le_s : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.invert_coordinate 0) K _ (by rw [← omega_span_at_zero D]; exact hφ)
  have h0 := existence_of_differentiable_determinant_function h_phi_le_s
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (nonzero_outside_prime_ideal h_bilinear_bound_2)

theorem omega_comp_det_nonzero [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) (D : IdealSheafDataStructure Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, reindexed_matrix_det (cons_derivations_and_epsilon (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : derivation_with_scalar_type k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact omega_faithful hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (derivation_basis_extension E) := by
    have h_sum_elim_eq :
        (fun j => ((E j, 0) : derivation_with_scalar_type k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold derivation_basis_extension
    rw [linearIndependent_finCons]
    refine ⟨h_sum_elim_eq ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : derivation_with_scalar_type k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : cons_derivations_and_epsilon (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ derivation_basis_extension E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [cons_derivations_and_epsilon, derivation_basis_extension, L]
  rw [hB]
  exact linear_indep_nonvanishing_det _ (hrows.map' L hL)

theorem valuation_eq_one_witt_vector_dual_submodule {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.invert_coordinate b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.invert_coordinate b₁ ≤ Y.invert_coordinate b)
    (hch : ∀ w ∈ Y.invert_coordinate b, w ∈ O) (h_stalk_in_subring : ∀ w ∈ Y.germ_image_set b q, w ∈ O)
    (hloc : kaehler_smoothness_witness_condition Y₀ Y g d b₁ b q z a l) (hoff : bounded_evaluation_condition_cone_bound_implication_chain g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have log_height_nonneg_5 : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (div_x_b_mem_fractional_ideal Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) log_height_nonneg_5
  have hz : ∀ i, z i ∈ O := fun i => h_stalk_in_subring _ (hloc.1 i).1
  have pi_ne_zero_2 : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := h_stalk_in_subring _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have h_prod_bound : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 h_prod_bound)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) pi_ne_zero_2, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem omega_scaled_in_valuation_ring (D : IdealSheafDataStructure Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.invert_coordinate b, w ∈ O) {w : derivation_with_scalar_type k K} {t : Y.invert_coordinate b}
    (ht : O.valuation (t : K) = 1) (h_const_apply : (t : K) • w ∈ associated_submodule Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ dual_submodule_at_branch Y₀ Y g d b₀ b := by
    rw [D.kaehler_span_eq b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.invert_coordinate b :=
    (show ∀ w' ∈ associated_submodule Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.invert_coordinate b from hω)
      _ h_const_apply
  rw [map_smul, smul_eq_mul] at h1
  have height_of_finite_family_nonneg : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ height_of_finite_family_nonneg (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem bounded_filtration_property [CharZero k] (hS : torsion_valuation_setup Y₀ Y g d n b₀) (D : IdealSheafDataStructure Y₀ Y g d b₀) :
    linear_independence_and_valuation_bound Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => omega_comp_det_nonzero hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.invert_coordinate b, w ∈ O := fun w hw => valuation_ring_membership_from_ratios hO hb hw
  obtain ⟨q, q_in_span_2, hq⟩ := maximal_prime_existence_valuation hch
  have h_stalk_in_subring : ∀ w ∈ Y.germ_image_set b q, w ∈ O := fun w hw => localized_module_valuation_ring_membership hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.growth_bound_local_lipschitz b q q_in_span_2
  obtain ⟨F, v, -, -, fatou_component, h_divisibility_4, hgen, -⟩ :=
    witt_basis_construction hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.germ_image_set b q ∧
      u⁻¹ ∈ Y.germ_image_set b q := fun m => exists_unit_in_fiber (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        valuation_eq_one_witt_vector_dual_submodule (hS.subalgebra_inclusion b) hch h_stalk_in_subring hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        unit_valuation_is_one_witt_vector_dual_submodule (h_stalk_in_subring _ (hu i).2.2.1) (h_stalk_in_subring _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have alg_map_in_oval : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact omega_scaled_in_valuation_ring D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have det_bound_divisibility : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [det_bound_divisibility]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) alg_map_in_oval,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact h_stalk_in_subring _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [fatou_component]
        rfl
      rw [wronskian_determinant_factorization v D.ω E α, derivation_basis_det_shift v h0 E]
      have height_bound_bilinear : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / nonzero_component_or_one z a m := by
        ext j m
        simp [(h_divisibility_4 (E j) 0).2 m]
      rw [height_bound_bilinear, derivation_det_proportional E z (nonzero_component_or_one z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [nonzero_component_or_one, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [nonzero_component_or_one, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
