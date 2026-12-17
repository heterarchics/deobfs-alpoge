import Proofs.fiberwise_factorization_shift
import Proofs.shift_compat_discriminant

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations)
open discriminant_fiber_algebra (denominator_2 quadratic_extension_data shift)

private theorem shift_eval_formula (pl : embedding_structure_sieve_bilinear_intersection_axioms) {R : Type} [CommRing R] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses)
    {p : ℕ → R} (hp : is_cone_point C p) (k : ℕ) (a : Fin k → R) :
    gen_element_of_index_schanuel_main_existence p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [discriminant_fiber_algebra.subalgebra_smul_coe_hahn_series, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem is_root_under_algebra_map {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : integral_data k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : denominator_2 u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [denominator_2, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [integral_data.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem fiberwise_factorization_holds : implies_fiberwise_factorization := by
  intro e amf_construction g n k d P S G M a a' hk hg hd hM h_p_divides ha ha'
  classical
  let C : P → step_function_structure_matrix_step_filtration_foundations ℂ g := fun p => (M p).tostep_function_structure_matrix_step_filtration_foundations
  obtain ⟨w, hw₁, hw₂, h_witness_93, hw⟩ := e.uniform_discriminant g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => h_p_divides (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => gen_element_of_index_schanuel_main_existence ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => gen_element_of_index_schanuel_main_existence ((M p).val i) (shift (C p) (k + 1) (a' p))
  have complex_sign_to_zmod2 : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => h_p_divides (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      shift_eval_formula e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (complex_sign_to_zmod2 i j)
    convert S.add_mem (complex_sign_to_zmod2 i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      shift_eval_formula e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (complex_sign_to_zmod2 i j)
    convert S.add_mem (complex_sign_to_zmod2 i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → resolution_configuration_properties k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := amf_construction k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, h_witness_93⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (pad_with_N (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have h_aeval_eq_6 : (C p).good_hypotheses := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.lattice_reduction_axioms.existence_shifted_curve h_aeval_eq_6 hg (a p)
  obtain ⟨f, hf, -⟩ := e.lattice_reduction_axioms.existence_shifted_curve h_aeval_eq_6 (hg.trans k.le_succ) (a' p)
  have intertwining_structured_decomposition_partition_3 : quadratic_extension_data φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have bounded_integral_power_and_root : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) h_aeval_eq_6).2 _ ((hM p).1.2 i)
    have h := is_root_under_algebra_map (w p) φ f χ intertwining_structured_decomposition_partition_3.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have cone_satisfaction : (w p).good_function_structure_probabilistic_independence_bounds ↔ (pad_with_N (w p).2).Separable :=
    ⟨fun h => h.2, (e.conclusion_f_2 (C p).ring g k d φ f (w p) (e.subalgebra_genus_properties_2.1 g (C p) h_aeval_eq_6) hk intertwining_structured_decomposition_partition_3).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun frame_derivative_formula => ?_, fun frame_derivative_formula => ?_⟩, ?_, fun i => ⟨bounded_integral_power_and_root i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := frame_derivative_formula
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst frame_derivative_formula
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← discriminant_fiber_algebra.separable_iff_discriminant_nonzero, ← cone_satisfaction]
    simp only [resolution_configuration_properties.good_function_structure_probabilistic_independence_bounds, u, integral_data.def_X, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, bounded_integral_power_and_root i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
