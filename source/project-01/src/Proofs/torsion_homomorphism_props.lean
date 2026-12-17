import Proofs.abelian_variety_l_function
import Proofs.character_torsion_finiteness

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.embedding_data_multivariate_system_framework
open Matrix matrix_quadratic_forms_2 galois_stabilizer_spec

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g : ℕ} (F : abelian_variety_multiplicative_structure A e g)

theorem box_eqv (N : ℕ+) (m m' : frobenius_energy_measure g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.frobenius_action 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def moment_matrix (N : ℕ+) : (frobenius_energy_measure g → ZMod N) →+ galois_stabilizer_spec.main_structure_unitary_approximation_setup A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((box_eqv F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem torsion_add_hom_apply (N : ℕ+) (m : frobenius_energy_measure g → ℤ) : moment_matrix F N (fun i => m i) = F.torsion fun i => m i / N :=
  (box_eqv F N _ m).2 (funext fun i => by simp)

theorem torsion_add_hom_injective (N : ℕ+) : Function.Injective (moment_matrix F N) := fun a b h => by simpa using (box_eqv F N _ _).1 h

theorem torsion_add_hom_smul (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (N : ℕ+) (p : frobenius_energy_measure g → ZMod N) : s • moment_matrix F N p = moment_matrix F N ((F.law s).map (· N) *ᵥ p) :=
  (F.frobenius_action s N _ _).2 (by simp)

theorem torsion_add_hom_surjective_onto_n_torsion (N : ℕ+) (R : galois_stabilizer_spec.main_structure_unitary_approximation_setup A) (o : (N : ℕ) • R = 0) : ∃ p, moment_matrix F N p = R := by
  have inj : Function.Injective (valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) := axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
  obtain ⟨z, hz⟩ := F.schematization_data_2.surj (valuation_ring_structure.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [torsion_add_hom_apply, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem zmod_cast_compatibility (s : galois_stabilizer_spec.stabilizer_of_intermediate_field K) (i j : frobenius_energy_measure g) : F.law s i j ∈ modular_family_torsion := by
  simp only [modular_family_torsion, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : frobenius_energy_measure g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : frobenius_energy_measure g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.frobenius_action s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.frobenius_action s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end complex_torus_lattice.P.embedding_data_multivariate_system_framework

open complex_torus_lattice.P.embedding_data_multivariate_system_framework CategoryTheory MonObj Multiplicative in
theorem complex_torus_lattice.P.main_result_6_2 (_ : complex_torus_lattice.restricted_product_properties) : complex_torus_lattice.dense_implies_nonempty_extension := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((matrix_quadratic_forms_2.motive_character_torsion_finiteness_result K).2 (to_algebra_object A) e).1
  let h : Multiplicative (galois_stabilizer_spec.main_structure_unitary_approximation_setup (to_algebra_object A)) →* main_structure_unitary_approximation_setup A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : stabilizer_of_intermediate_field K → Matrix (matrix_quadratic_form_bounds.fin_g_coproduct A.topological_krull_dim_nat_ramification_uniformization) (matrix_quadratic_form_bounds.fin_g_coproduct A.topological_krull_dim_nat_ramification_uniformization) modular_family_torsion := fun s => .of fun i j => ⟨F.law (implies_4 s) i j, zmod_cast_compatibility F _ i j⟩
  have reflection_fixes_v := Matrix.map_injective (m := matrix_quadratic_form_bounds.fin_g_coproduct A.topological_krull_dim_nat_ramification_uniformization) (n := matrix_quadratic_form_bounds.fin_g_coproduct A.topological_krull_dim_nat_ramification_uniformization) (f := modular_family_torsion.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, reflection_fixes_v (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    reflection_fixes_v ((F.law.map_mul (implies_4 s) (implies_4 t)).trans (Matrix.map_mul (f := modular_family_torsion.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (moment_matrix F n)), fun n => ⟨hi.comp (torsion_add_hom_injective F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg galois_stabilizer_spec.valuation_ring_structure.hom (torsion_add_hom_smul F (implies_4 s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg galois_stabilizer_spec.valuation_ring_structure.hom (torsion_add_hom_apply F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := torsion_add_hom_surjective_onto_n_torsion F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg galois_stabilizer_spec.valuation_ring_structure.hom q⟩
