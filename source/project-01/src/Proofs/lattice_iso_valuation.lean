module

public import Proofs.submodule_relation_properties_2
public import Proofs.isometric_lattice_embedding

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open valued_lattice matroid_structure_entropy_decomposition_determinant_2 finite_strict_complete_distance
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L'] {P : L → L' → Prop}

theorem approximate_isomorphism_existence (iso : ∀ {a a' b b'}, P a a' → P b b' → discr_abs_ge_one a' b' = discr_abs_ge_one a b)
    (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → discr_abs_ge_one c x' ≤ discr_abs_ge_one a x := by
  choose b hb of_target using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := bounded_seq_has_limit b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [triangle_inequality_relation (b m) a (b n), dist_comm_modular_lattice_metric_2 (b m) a, of_target m, of_target n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (discr_abs_ge_one a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, triangle_inequality_relation c (b' n) x', dist_comm_modular_lattice_metric_2 c (b' n), triangle_inequality_relation (b n) a x, dist_comm_modular_lattice_metric_2 (b n) a, of_target n]

theorem lattice_iso_from_valuation (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → discr_abs_ge_one a' b' = discr_abs_ge_one a b := fun {a a' b b'} ha hb => by
    simp only [discr_abs_ge_one]
    linarith [val_add_lattice a b, val_add_lattice a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using approximate_isomorphism_existence iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_sum_zero (le_antisymm ((hf a a a' h).trans_eq (dist_self_eq_zero_modular_lattice_metric a)) (symmetric_rel_nonneg _ _))
  have realized_L_lipschitz : ∀ a b, discr_abs_ge_one (f a) (f b) ≤ discr_abs_ge_one a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense b (ε / 2) (half_pos hε)
    linarith [triangle_inequality_relation (f a) x' (f b), dist_comm_modular_lattice_metric_2 x' (f b), hf a x x' hx, hf b x x' hx, triangle_inequality_relation a b x]
  have complex_sign_to_zmod2 : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 (f a) x')
    have h₂ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine lipschitz_extension_to_linear dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (realized_L_lipschitz _ _).trans (dist_sup_le_dist ..)) (fun _ _ => (dist_sup_le_dist ..).trans (realized_L_lipschitz _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine lipschitz_extension_to_linear dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (realized_L_lipschitz _ _).trans (dist_sup_le_dist ..)) (fun _ _ => (dist_sup_le_dist ..).trans (realized_L_lipschitz _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => val_antisymm (mono.map_inf_le a b) ?_⟩, ext, complex_sign_to_zmod2⟩
  have h := val_add_lattice (f a) (f b)
  rw [← hsup, complex_sign_to_zmod2, complex_sign_to_zmod2, complex_sign_to_zmod2] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [complex_sign_to_zmod2 (a ⊓ b), val_add_lattice a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : finite_strict_complete_distance.{u} R}

theorem comul_rank_add_one {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    r_log_bound (B.reindex_T t : N.Sub ι) = r_log_bound (⊤ : N.Sub ι) + r_log_bound B - r_log_bound ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [rel_toReal_eq_rank_sub le_sup_right, rel_toReal_eq_rank_sub le_top] at e
  linarith

theorem lattice_iso_extension {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (sub_equiv_card : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → r_log_bound A' = r_log_bound A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ epsilon_closure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N'.tomatroid_structure_entropy_decomposition_determinant_2, preserves_length χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    lattice_iso_from_valuation (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) sub_equiv_card sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), r_log_bound (f ι A) = r_log_bound A := hlg
  have realized_L_lipschitz : ∀ ι [Fintype ι] (A B : N.Sub ι), discr_abs_ge_one (f ι A) (f ι B) ≤ discr_abs_ge_one A B := fun ι _ =>
    sub_map_distance_le (OrderHomClass.mono (f ι)) (hlg ι)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine lipschitz_extension_to_linear (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (realized_L_lipschitz κ (A.map t) (B.map t)).trans (rel_map_le_matroid_filtration_valuation t A B)
    · exact (rel_map_le_matroid_filtration_valuation t (f ι A) (f ι B)).trans (realized_L_lipschitz ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => valued_complete_lattice.val_nonpos_eq_bot ((hlg ι ⊥).trans val_bot_eq_zero_matroid_filtration_valuation).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.reindex_T t) = (f κ B).reindex_T t := fun {ι κ} _ _ t B => by
    refine rank_antisymm_matroid_filtration_valuation_2 (Sub.sub_map_le_iff_le_comap.1 ?_) (le_of_eq ?_)
    · rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact OrderHomClass.mono (f κ) (Sub.sub_comap_map_le_submodule_lattice_operations t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
        exact SupHomClass.map_sup (f κ) _ B
      rw [comul_rank_add_one, ← e, ← htop, hlg, hlg, hlg, hlg, comul_rank_add_one]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hcomap⟩, hlg, ext⟩

end entropy_decomposition_determinant.galois_correspondence_rank
