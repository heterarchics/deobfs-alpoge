module
public import Proofs.ext_prime_ideal_lift
public import Proofs.valuation_ideal_bounds
public import Proofs.good_submodule_lattice
public import Proofs.embeddings_frobenius_kernel

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem prime_ideal_fiber_cardinality_bound (P : Nat.Primes) (s : Finset (place_type_measure_minkowski_constructions L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.ker_2 = 𝔓)).card ≤ ramification_index_log L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.ker_2 = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨hp0_witness, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ hp0_witness
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (algebraic_closure_zmod P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.ker_2 = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [same_kernel_characterized_by_frobenius (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := kernel_is_maximal_lies_over_p (L := L) (P₀ : ℕ) ι₀
  have h3 : ramification_index_log L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold ramification_index_log
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem rational_prime_in_prime_ideal (P : Nat.Primes) (p : place_type_measure_minkowski_constructions L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.ker_2 := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact prime_in_ker ι

theorem volume_identity_matrix_submodule (p : place_type_measure_minkowski_constructions L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (ramification_index_log L p.1.P p.1.ker_2 : ℝ≥0∞) * (h.ext_local_ring_construction p).delta_i t S =
      (h.A.pl p.1.P).T.rel (h.A.stab_preserved_under p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.ext_prime_ideal_witness p).u κ')
        (subobject_map_matrix (h.A.pl p.1.P).T h.ω t (h.A.stab_preserved_under p.1.P (h.e κ S)) ⊓ (h.ext_prime_ideal_witness p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.scalar_map_padic_val_property p.1.P := h.pl_prime_property p.1.P
  have hB := (h.A.approx_dual_basis p.1.P (h.e κ S)).1
  have hBs := h.localized_e_is_good p.1.P S
  have key : (h.ext_local_ring_construction p).delta_i t S = (h.ext_prime_ideal_witness p).reduction_data.T'.rel (h.def_torsion_subgroup p (h.ext_prime_ideal_witness p).reduction_data (S.map (toF t)))
      ((h.ext_prime_ideal_witness p).reduction_data.iso κ' ((((h.ext_prime_ideal_witness p).reduction_data.iso κ).symm (h.def_torsion_subgroup p (h.ext_prime_ideal_witness p).reduction_data S)).map t)) := rfl
  rw [key, ← (h.ext_prime_ideal_witness p).reduction_data.rel_scaling, (h.ext_prime_ideal_witness p).reduction_data.matrix_sub_property,
    h.torsion_subgroup_J_invariant p (h.ext_prime_ideal_witness p).reduction_data (h.ext_prime_ideal_witness p).ε (h.ext_prime_ideal_witness p).hε (h.ext_prime_ideal_witness p).epsilon_minus_one_mem (h.ext_prime_ideal_witness p).hε0
      (h.ext_prime_ideal_witness p).hu (h.ext_prime_ideal_witness p).hu' (h.ext_prime_ideal_witness p).hcard,
    h.torsion_subgroup_J_invariant p (h.ext_prime_ideal_witness p).reduction_data (h.ext_prime_ideal_witness p).ε (h.ext_prime_ideal_witness p).hε (h.ext_prime_ideal_witness p).epsilon_minus_one_mem (h.ext_prime_ideal_witness p).hε0
      (h.ext_prime_ideal_witness p).hu (h.ext_prime_ideal_witness p).hu' (h.ext_prime_ideal_witness p).hcard,
    matrix_map_commutes_with_meet _ _ hT (h.ext_prime_ideal_witness p).hε (h.ext_prime_ideal_witness p).hu (h.ext_prime_ideal_witness p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def epsilon_element_at_prime (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if h_witness_3_3 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_witness_3_3.1
    (h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).ε
  else fun _ => 0

open Classical in
def submodule_at_prime (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if h_witness_3_3 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_witness_3_3.1
    (h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem epsilon_submodule_properties (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L))
    (h_witness_3_3 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    telescoping_sequence P (h.epsilon_element_at_prime P hP 𝔓) ∧ (∀ N : ℕ, h.epsilon_element_at_prime P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.epsilon_element_at_prime P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      coherent_subobject_family (h.A.pl P).T h.ω (h.epsilon_element_at_prime P hP 𝔓) (h.submodule_at_prime P hP 𝔓) := by
  haveI := h_witness_3_3.1
  unfold epsilon_element_at_prime submodule_at_prime
  rw [dif_pos h_witness_3_3, dif_pos h_witness_3_3]
  exact ⟨(h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).hε, (h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).epsilon_minus_one_mem, (h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).hε0,
    (h.prime_ideal_membership_witness hP 𝔓 h_witness_3_3.2).hu⟩

theorem local_factor_relation_single_prime (P : Nat.Primes) (hP : good_function_structure_probabilistic_independence_bounds L P) (𝔓 : Ideal (𝓞 L)) (p : place_type_measure_minkowski_constructions L) (hp : p.1.P = P)
    (hk : p.1.ker_2 = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (ramification_index_log L P 𝔓 : ℝ≥0∞) * (h.ext_local_ring_construction p).delta_i t S =
      (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
        (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.volume_identity_matrix_submodule ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have h_witness_3_3 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, prime_in_ker ι⟩
  unfold submodule_at_prime
  rw [dif_pos h_witness_3_3]
  rfl

theorem sum_local_factors_bound (P : Nat.Primes) (s : Finset (place_type_measure_minkowski_constructions L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.ext_local_ring_construction p).delta_i t S ≤ h.A.prime_local_relation_measure P (basis_matrix_lift h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : good_function_structure_probabilistic_independence_bounds L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.scalar_map_padic_val_property P := h.pl_prime_property P
  have hB := (h.A.approx_dual_basis P (h.e κ S)).1
  have hBs := h.localized_e_is_good P S
  have hX := (h.A.approx_dual_basis P (h.e κ' (S.map (toF t)))).1
  have hXs := h.localized_e_is_good P (S.map (toF t))
  have hY : subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.map_preserves _ _ hB.1
  have h_im_symm := is_good_submodule_matrix_map t hBs
  have y_in_orbit : subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hB.2.1).trans (pow_map_matrix_bound _)
  have key : h.A.prime_local_relation_measure P (basis_matrix_lift h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.stab_preserved_under P (h.e κ' (S.map (toF t)))) (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S))) := by
    unfold matroid_structure_entropy_decomposition_determinant_3.prime_local_relation_measure subobject_map_matrix
    rw [h.e_commutes_with_matrix_map]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.ker_2), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 h_witness_3_3
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h_witness_3_3
    exact ⟨ext_prime_component_is_prime p, rational_prime_in_prime_ideal P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.ext_local_ring_construction p).delta_i t S
      = ∑ 𝔓 ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.ker_2), ∑ p ∈ s with p.1.ker_2 = 𝔓, (h.ext_local_ring_construction p).delta_i t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : place_type_measure_minkowski_constructions L => p.1.ker_2)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : place_type_measure_minkowski_constructions L => p.1.ker_2),
          (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
            (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 h_witness_3_3 => ?_
        haveI := (hs' 𝔓 h_witness_3_3).1
        have rational_in_zmultiples_implies_zero : 0 < ramification_index_log L P 𝔓 := (residue_field_cardinality_field_valuation_galois 𝔓 (hs' 𝔓 h_witness_3_3).2).1
        have hF : ∀ p ∈ s.filter (fun p : place_type_measure_minkowski_constructions L => p.1.ker_2 = 𝔓),
            (ramification_index_log L P 𝔓 : ℝ≥0∞) * (h.ext_local_ring_construction p).delta_i t S =
              (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
                (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.local_factor_relation_single_prime P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := prime_ideal_fiber_cardinality_bound P s hs 𝔓
        have h0 : (ramification_index_log L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast rational_in_zmultiples_implies_zero.ne'
        have htop : (ramification_index_log L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (ramification_index_log L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.ker_2 = 𝔓, (h.ext_local_ring_construction p).delta_i t S ≤
            (ramification_index_log L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
              (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.ker_2 = 𝔓, (h.ext_local_ring_construction p).delta_i t S
            = (ramification_index_log L P 𝔓 : ℝ≥0∞)⁻¹ * ((ramification_index_log L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.ker_2 = 𝔓, (h.ext_local_ring_construction p).delta_i t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (ramification_index_log L P 𝔓 : ℝ≥0∞)⁻¹ * ((ramification_index_log L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
                (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.stab_preserved_under P (h.e κ' (S.map (toF t))) ⊓ h.submodule_at_prime P hP 𝔓 κ')
                (subobject_map_matrix (h.A.pl P).T h.ω t (h.A.stab_preserved_under P (h.e κ S)) ⊓ h.submodule_at_prime P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        sum_rel_bound _ _ hT (fun N a ha => intersection_of_prime_powers_is_span hP N a ha) _ hs' (h.epsilon_element_at_prime P hP)
          (fun 𝔓 h_witness_3_3 => (h.epsilon_submodule_properties P hP 𝔓 (hs' 𝔓 h_witness_3_3)).1)
          (fun 𝔓 h_witness_3_3 => (h.epsilon_submodule_properties P hP 𝔓 (hs' 𝔓 h_witness_3_3)).2.1)
          (fun 𝔓 h_witness_3_3 => (h.epsilon_submodule_properties P hP 𝔓 (hs' 𝔓 h_witness_3_3)).2.2.1) (h.submodule_at_prime P hP)
          (fun 𝔓 h_witness_3_3 => (h.epsilon_submodule_properties P hP 𝔓 (hs' 𝔓 h_witness_3_3)).2.2.2) _ _ hX.1 hXs hX.2.1 hY h_im_symm y_in_orbit

end Ext

end additive_combinatorics_sieve.Field

