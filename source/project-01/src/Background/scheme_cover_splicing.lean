import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.koszul_transition_maps
import Background.tower_morphism_descent
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

theorem diagram_isomorphism_implies_equivalence {X : Scheme.{u}} (d d' : scheme_tower X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (cover_by_balls : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.to_sphereLike.filtration_isomorphic d'.to_sphereLike := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.to_sphereLike_length), ?_, ?_, ?_⟩
  · rw [d.to_sphereLike_length, d'.to_sphereLike_length]
    exact hlen
  · rw [d'.to_sphereLike_isoZero, d.to_sphereLike_isoZero]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  · intro i hi
    rw [d'.to_sphereLike_map, d.to_sphereLike_map]
    exact map_commutes_homogeneous_component_linear_forms_and_integrality_conditions i (lt_of_lt_of_eq hi d.to_sphereLike_length)
  · intro i hi
    rw [d'.to_sphereLike_center, d.to_sphereLike_center]
    exact cover_by_balls i (lt_of_lt_of_eq hi d.to_sphereLike_length)

theorem chain_membership_witness {X : Scheme.{u}} (s : blowup_sequence X) :
    (to_diagram s).to_sphereLike.filtration_isomorphic s := by
  refine ⟨(to_sphereLike_length (to_diagram s)).trans (to_diagram_length s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have norm_nonneg_z : (to_diagram s).to_sphereLike.isoZero = s.isoZero :=
      (to_sphereLike_isoZero (to_diagram s)).trans (shift_iso_zero_eq_original_iso_zero s)
    have hz : (to_diagram s).to_sphereLike.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (to_diagram s).to_sphereLike.blowup_sequence_term 0 ≅ X => e.hom) norm_nonneg_z
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (to_diagram s).to_sphereLike.blowup_sequence_step i = s.blowup_sequence_step i :=
      (to_sphereLike_map (to_diagram s) i).trans (shift_map_eq_original_map s i)
    exact (Category.id_comp (s.blowup_sequence_step i)).trans
      ((Category.comp_id ((to_diagram s).to_sphereLike.blowup_sequence_step i)).trans hb).symm
  · intro i _
    have hc : (to_diagram s).to_sphereLike.center i = s.center i :=
      (to_sphereLike_center (to_diagram s) i).trans (shift_center_eq_original_center s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.blowup_sequence_term i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : scheme_tower X := trivial_filtration X

@[simp]
theorem empty_cover_length_zero (X : Scheme.{u}) : (empty X).length = 0 :=
  trivial_filtration_length_zero X

@[simp]
theorem empty_cover_obj_eq_scheme (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  trivial_filtration_obj_eq_X X i

@[simp]
theorem empty_cover_iso_zero (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  trivial_filtration_iso_zero_refl X

theorem splice_obj_at_length_tower_diagram_isomorphism_3 {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.build_combined_tower t).obj j = s.obj s.length := by
  subst h
  exact concat_obj_leq_length s t le_rfl

theorem splice_obj_beyond_length_tower_diagram_isomorphism_3 {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.build_combined_tower t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [concat_obj_gt_length s t (by omega), h2]

def splice_iso_tower_diagram_isomorphism_3 {X : Scheme.{u}} (s : scheme_tower X) (t : scheme_tower (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.build_combined_tower t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t hi h)
  else
    eqToIso (splice_obj_at_length_tower_diagram_isomorphism_3 s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem splice_iso_zero_compat {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) :
    (s.splice_iso_tower_diagram_isomorphism_3 t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3 s t rfl) := by
  unfold splice_iso_tower_diagram_isomorphism_3
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem splice_iso_hom_positive {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.splice_iso_tower_diagram_isomorphism_3 t i j h).hom = eqToHom (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t hi h) := by
  unfold splice_iso_tower_diagram_isomorphism_3
  rw [dif_pos hi, eqToIso.hom]

private theorem splice_iso_hom_succ {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.splice_iso_tower_diagram_isomorphism_3 t (i + 1) (j + 1) h).hom =
      eqToHom (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t (Nat.succ_pos i) h) :=
  splice_iso_hom_positive s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem splice_iso_hom_zero {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.splice_iso_tower_diagram_isomorphism_3 t 0 j h).hom =
      eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3 s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold splice_iso_tower_diagram_isomorphism_3
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem cover_map_eq_conjugation {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem splice_map_compat {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.build_combined_tower t).map j ≫ (s.splice_iso_tower_diagram_isomorphism_3 t i j h).hom =
      (s.splice_iso_tower_diagram_isomorphism_3 t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [splice_iso_hom_positive s                  t i j hi h,
      splice_iso_hom_succ s t i                j (by omega),
      concat_map_gt_length s t hgt,
      cover_map_eq_conjugation t (show j -          s.length = i by omega)]
    simp
  · have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by omega
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have hj : j = s.length :=   by omega
    subst hj
    rw [splice_iso_hom_zero                 s t s.length h,
      splice_iso_hom_succ                   s t 0 s.length (by omega),
      concat_map_at_length s                 t]
    simp

private theorem center_comap_eq {Z Y : Scheme.{u}} (t : scheme_tower Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem ideal_sheaf_comap_eq_tower_diagram_isomorphism {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem splice_center_eq {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.build_combined_tower t).center j = (t.center i).comap (s.splice_iso_tower_diagram_isomorphism_3 t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.splice_iso_tower_diagram_isomorphism_3 t 0 s.length h).hom =
        eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3 s t rfl) ≫ t.isoZero.inv := by
      unfold splice_iso_tower_diagram_isomorphism_3
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [center_of_append_at_length, hiso]
    exact ideal_sheaf_comap_eq_tower_diagram_isomorphism _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.splice_iso_tower_diagram_isomorphism_3 t       i j h = eqToIso (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t hi h) := by
      unfold splice_iso_tower_diagram_isomorphism_3
      exact dif_pos hi
    rw [center_of_append_above_length s t hj, hiso]
    exact center_comap_eq                 t (show j - s.length = i by omega) _ _

def divergence_chain_morphism {X' X : Scheme.{u}} (d' : scheme_tower X') (d : scheme_tower X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.to_sphereLike.length) : d'.to_sphereLike.blowup_sequence_term i ⟶ d.to_sphereLike.blowup_sequence_term i :=
  eqToHom (to_sphereLike_obj d' i) ≫ c i (hi.trans_eq (to_sphereLike_length d')) ≫
    eqToHom (to_sphereLike_obj d i).symm

private theorem equal_length_implies_equal_underlying_length {X' X : Scheme.{u}} {d' : scheme_tower X'} {d : scheme_tower X}
    (hlen : d'.length = d.length) : d'.to_sphereLike.length = d.to_sphereLike.length := by
  rw [to_sphereLike_length, to_sphereLike_length]
  exact hlen

private theorem zero_component_compatibility {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : scheme_tower X'}
    {d : scheme_tower X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    divergence_chain_morphism d' d c 0 (Nat.zero_le _) ≫ d.to_sphereLike.isoZero.hom = d'.to_sphereLike.isoZero.hom ≫ g := by
  have hp : divergence_chain_morphism d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.to_sphereLike.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.to_sphereLike.blowup_sequence_term 0 ≅ X => e.hom) (to_sphereLike_isoZero d)
  have hz' : d'.to_sphereLike.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.to_sphereLike.blowup_sequence_term 0 ≅ X' => e.hom) (to_sphereLike_isoZero d')
  rw [hp, hz, hz']
  exact house_zero_eq_zero_house_function_and_theta_polynomials

private theorem pullback_preserved_under_morphism {X' X : Scheme.{u}} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.to_sphereLike.length) :
    IsPullback (divergence_chain_morphism d' d c (i + 1) hi) (d'.to_sphereLike.blowup_sequence_step i) (d.to_sphereLike.blowup_sequence_step i)
      (divergence_chain_morphism d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (to_sphereLike_length d')
  have h1 : divergence_chain_morphism d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : divergence_chain_morphism d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, to_sphereLike_map, to_sphereLike_map]
  exact hpb i hi'

private theorem ideal_sheaf_comap_transport {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (left_kernel_of_one_minus_eps : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq left_kernel_of_one_minus_eps
  rw [hI2, hJ2, h]
  simp

private theorem center_compatibility_tower_diagram_isomorphism {X' X : Scheme.{u}} {d' : scheme_tower X'} {d : scheme_tower X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.to_sphereLike.length) :
    d'.to_sphereLike.center i = (d.to_sphereLike.center i).comap (divergence_chain_morphism d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (to_sphereLike_length d')
  have key := ideal_sheaf_comap_transport (to_sphereLike_obj d' i) (to_sphereLike_obj d i) (c i h1.le)
    (d.to_sphereLike.center i) (d.center i) (d'.to_sphereLike.center i) (d'.center i)
    (heq_of_eq (to_sphereLike_center d i)) (heq_of_eq (to_sphereLike_center d' i)) (hc i h1)
  exact key

def of_exists_comp {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : scheme_tower X')
    (d : scheme_tower X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (house_zero_eq_zero_house_function_and_theta_polynomials : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    morphism_of_tower_data g d'.to_sphereLike d.to_sphereLike where
  comp := divergence_chain_morphism d' d c
  comp_zero := zero_component_compatibility c house_zero_eq_zero_house_function_and_theta_polynomials
  pullback := pullback_preserved_under_morphism c hpb
  length_eq := equal_length_implies_equal_underlying_length hlen
  center_eq := center_compatibility_tower_diagram_isomorphism c hc

end scheme_tower

namespace morphism_of_tower_data

def top_stratum_inclusion {X' X : Scheme.{u}} {g : X' ⟶ X} {t : blowup_sequence X'} {s : blowup_sequence X}
    (D : morphism_of_tower_data g t s) : t.blowup_sequence_term t.length ⟶ s.blowup_sequence_term s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.blowup_sequence_term n) D.length_eq)

theorem terminal_morphism_unfold {X' X : Scheme.{u}} {g : X' ⟶ X} {t : blowup_sequence X'} {s : blowup_sequence X}
    (D : morphism_of_tower_data g t s) :
    D.top_stratum_inclusion = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.blowup_sequence_term n) D.length_eq) :=
  rfl

end morphism_of_tower_data

namespace scheme_tower

def iterated_divergence_morphism {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i : ℕ) (hi : i ≤ (s'.build_combined_tower t').length) :
    (s'.build_combined_tower t').obj i ⟶ (s.build_combined_tower t).obj i :=
  have hlen : s'.length = s.length :=
    (to_sphereLike_length s').symm.trans (D.length_eq.trans (to_sphereLike_length s))
  have norm_inv_two_i_complex_le_one : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (concat_obj_leq_length s' t' h) ≫ eqToHom (to_sphereLike_obj s' i).symm ≫
      D.comp i (h.trans_eq (to_sphereLike_length s').symm) ≫ eqToHom (to_sphereLike_obj s i) ≫
        eqToHom (concat_obj_leq_length s t (show i ≤ s.length by omega)).symm
  else
    (s'.splice_iso_tower_diagram_isomorphism_3 t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (to_sphereLike_obj t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (to_sphereLike_length t').symm) ≫
          eqToHom (to_sphereLike_obj t (i - s'.length)) ≫
            (s.splice_iso_tower_diagram_isomorphism_3 t (i - s'.length) i (by omega)).inv

theorem iterated_divergence_length_eq {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    (s'.build_combined_tower t').length = (s.build_combined_tower t).length := by
  have h1 : s'.length = s.length :=
    (to_sphereLike_length s').symm.trans (D.length_eq.trans (to_sphereLike_length s))
  have h2 : t'.length = t.length :=
    (to_sphereLike_length t').symm.trans (D'.length_eq.trans (to_sphereLike_length t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem eqToHom_composition_cancellation {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (map_to_x : R ⟶ X) (morphism_r_to_x : R' ⟶ X) (h_morphism_2 : Q ⟶ X') (morphism_q_to_x : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq morphism_r_to_x map_to_x) (h2 : HEq morphism_q_to_x h_morphism_2)
    (key : u ≫ morphism_r_to_x = morphism_q_to_x ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ map_to_x =
      (eqToHom a₁ ≫ h_morphism_2) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : morphism_r_to_x = map_to_x := eq_of_heq h1
  have e2 : morphism_q_to_x = h_morphism_2 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem iterated_divergence_zero_compatibility {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    iterated_divergence_morphism g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.build_combined_tower t).isoZero.hom =
      (s'.build_combined_tower t').isoZero.hom ≫ g := by
  rw [concat_iso_zero_hom s t, concat_iso_zero_hom s' t']
  refine eqToHom_composition_cancellation (concat_obj_leq_length s' t' (Nat.zero_le _))
    (to_sphereLike_obj s' 0).symm (to_sphereLike_obj s 0) (concat_obj_leq_length s t (Nat.zero_le _)).symm
    (concat_obj_zero s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.to_sphereLike.isoZero.hom
    s'.isoZero.hom s'.to_sphereLike.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.to_sphereLike.blowup_sequence_term 0 ≅ X => e.hom) (to_sphereLike_isoZero s))
  · exact heq_of_eq (congrArg (fun e : s'.to_sphereLike.blowup_sequence_term 0 ≅ X' => e.hom) (to_sphereLike_isoZero s'))

private theorem pullback_transport_iso {valuation_derivation_degree valuation_embedding_lifting x1_2 lift_family_to polynomially_bounded_transcendence_valuation_bounds abc_exponent_bound field_bound_b_exponential integral_closure_of_integers_in_algebraic_closure : Scheme.{u}}
    {fst : valuation_derivation_degree ⟶ valuation_embedding_lifting} {snd : valuation_derivation_degree ⟶ x1_2} {f : valuation_embedding_lifting ⟶ lift_family_to} {gg : x1_2 ⟶ lift_family_to}
    (h : IsPullback fst snd f gg)
    (eisenstein_e2 : valuation_derivation_degree ≅ polynomially_bounded_transcendence_valuation_bounds) (eA : valuation_embedding_lifting ≅ abc_exponent_bound) (eB : x1_2 ≅ field_bound_b_exponential) (inverse_twelve_k_sq : lift_family_to ≅ integral_closure_of_integers_in_algebraic_closure)
    {prod_fst_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ abc_exponent_bound} {prod_snd_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ field_bound_b_exponential} {f' : abc_exponent_bound ⟶ integral_closure_of_integers_in_algebraic_closure} {morphism_b_to_analytic : field_bound_b_exponential ⟶ integral_closure_of_integers_in_algebraic_closure}
    (h1 : prod_fst_instance = eisenstein_e2.inv ≫ fst ≫ eA.hom) (h2 : prod_snd_instance = eisenstein_e2.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ inverse_twelve_k_sq.hom) (h4 : morphism_b_to_analytic = eB.inv ≫ gg ≫ inverse_twelve_k_sq.hom) :
    IsPullback prod_fst_instance prod_snd_instance f' morphism_b_to_analytic := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso eisenstein_e2 eA eB inverse_twelve_k_sq ?_ ?_ ?_ ?_ <;> simp

private theorem pullback_transport_eq {valuation_derivation_degree valuation_embedding_lifting x1_2 lift_family_to polynomially_bounded_transcendence_valuation_bounds abc_exponent_bound field_bound_b_exponential integral_closure_of_integers_in_algebraic_closure : Scheme.{u}}
    {fst : valuation_derivation_degree ⟶ valuation_embedding_lifting} {snd : valuation_derivation_degree ⟶ x1_2} {f : valuation_embedding_lifting ⟶ lift_family_to} {gg : x1_2 ⟶ lift_family_to}
    (h : IsPullback fst snd f gg)
    (poly_range_in_domain : polynomially_bounded_transcendence_valuation_bounds = valuation_derivation_degree) (ex : valuation_embedding_lifting = abc_exponent_bound) (eval_mv_poly_map : x1_2 = field_bound_b_exponential) (int_mv_polynomial_eval : lift_family_to = integral_closure_of_integers_in_algebraic_closure)
    {prod_fst_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ abc_exponent_bound} {prod_snd_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ field_bound_b_exponential} {f' : abc_exponent_bound ⟶ integral_closure_of_integers_in_algebraic_closure} {morphism_b_to_analytic : field_bound_b_exponential ⟶ integral_closure_of_integers_in_algebraic_closure}
    (h1 : prod_fst_instance = eqToHom poly_range_in_domain ≫ fst ≫ eqToHom ex)
    (h2 : prod_snd_instance = eqToHom poly_range_in_domain ≫ snd ≫ eqToHom eval_mv_poly_map)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom int_mv_polynomial_eval)
    (h4 : morphism_b_to_analytic = eqToHom eval_mv_poly_map.symm ≫ gg ≫ eqToHom int_mv_polynomial_eval) :
    IsPullback prod_fst_instance prod_snd_instance f' morphism_b_to_analytic := by
  subst poly_range_in_domain
  subst ex
  subst eval_mv_poly_map
  subst int_mv_polynomial_eval
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem pullback_transport_mixed {valuation_derivation_degree valuation_embedding_lifting x1_2 lift_family_to polynomially_bounded_transcendence_valuation_bounds abc_exponent_bound field_bound_b_exponential integral_closure_of_integers_in_algebraic_closure : Scheme.{u}}
    {fst : valuation_derivation_degree ⟶ valuation_embedding_lifting} {snd : valuation_derivation_degree ⟶ x1_2} {f : valuation_embedding_lifting ⟶ lift_family_to} {gg : x1_2 ⟶ lift_family_to}
    (h : IsPullback fst snd f gg)
    (poly_range_in_domain : polynomially_bounded_transcendence_valuation_bounds = valuation_derivation_degree) (ex : valuation_embedding_lifting = abc_exponent_bound) (eval_mv_poly_map : x1_2 ≅ field_bound_b_exponential) (int_mv_polynomial_eval : lift_family_to ≅ integral_closure_of_integers_in_algebraic_closure)
    {prod_fst_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ abc_exponent_bound} {prod_snd_instance : polynomially_bounded_transcendence_valuation_bounds ⟶ field_bound_b_exponential} {f' : abc_exponent_bound ⟶ integral_closure_of_integers_in_algebraic_closure} {morphism_b_to_analytic : field_bound_b_exponential ⟶ integral_closure_of_integers_in_algebraic_closure}
    (h1 : prod_fst_instance = eqToHom poly_range_in_domain ≫ fst ≫ eqToHom ex)
    (h2 : prod_snd_instance = eqToHom poly_range_in_domain ≫ snd ≫ eval_mv_poly_map.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ int_mv_polynomial_eval.hom)
    (h4 : morphism_b_to_analytic = eval_mv_poly_map.inv ≫ gg ≫ int_mv_polynomial_eval.hom) :
    IsPullback prod_fst_instance prod_snd_instance f' morphism_b_to_analytic := by
  subst poly_range_in_domain
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine pullback_transport_iso h (Iso.refl _) (Iso.refl _) eval_mv_poly_map int_mv_polynomial_eval ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem eq_to_hom_chain_collapse {A B good_pair_condition_algebraic_independence_heights_3 d_eq_to_hom_chain galois_root_adjoin h_diophantine_class C left_minus_right_mul : Scheme.{u}} (f : good_pair_condition_algebraic_independence_heights_3 ⟶ galois_root_adjoin)
    (a1 : A = B) (a2 : B = d_eq_to_hom_chain) (e1 : d_eq_to_hom_chain = good_pair_condition_algebraic_independence_heights_3) (e2 : galois_root_adjoin = h_diophantine_class) (box_power : h_diophantine_class = C) (box_scalar_multiple : C = left_minus_right_mul)
    (c1 : A = good_pair_condition_algebraic_independence_heights_3) (c2 : galois_root_adjoin = left_minus_right_mul) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom box_power ≫ eqToHom box_scalar_multiple
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst box_power
  subst box_scalar_multiple
  simp

private theorem lhs_eq_via_isomorphism_transport {P Q good_pair_condition_algebraic_independence_heights_3 galois_root_adjoin S1 kth_power_subalgebra_galois_action : Scheme.{u}}
    (tm : good_pair_condition_algebraic_independence_heights_3 ⟶ galois_root_adjoin) (term_one_x : S1 ≅ good_pair_condition_algebraic_independence_heights_3) (total_scale : kth_power_subalgebra_galois_action ≅ galois_root_adjoin) (u : S1 ⟶ kth_power_subalgebra_galois_action)
    (hz : u ≫ total_scale.hom = term_one_x.hom ≫ tm)
    (c1 : good_pair_condition_algebraic_independence_heights_3 = P) (c2 : galois_root_adjoin = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (term_one_x ≪≫ eqToIso c1).inv ≫ u ≫ (total_scale ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem is_pullback_comp_succ {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : scheme_tower Y'}
    {d : scheme_tower Y} (E : morphism_of_tower_data gg d'.to_sphereLike d.to_sphereLike) (i : ℕ)
    (hi : i < d'.to_sphereLike.length) (h1 : i + 1 ≤ d'.to_sphereLike.length) (h2 : i ≤ d'.to_sphereLike.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← to_sphereLike_map d' i, ← to_sphereLike_map d i]
  exact E.pullback i hi

private theorem is_pullback_comp_one_zero {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : scheme_tower Y'}
    {d : scheme_tower Y} (E : morphism_of_tower_data gg d'.to_sphereLike d.to_sphereLike)
    (hi : 0 < d'.to_sphereLike.length) (h1 : 1 ≤ d'.to_sphereLike.length) (h2 : 0 ≤ d'.to_sphereLike.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  is_pullback_comp_succ E 0 hi h1 h2

private theorem eq_to_hom_map_congr {Y : Scheme.{u}} (d : scheme_tower Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem comp_eq_to_hom_congr {X' X : Scheme.{u}} {g : X' ⟶ X} {u : blowup_sequence X'}
    {v : blowup_sequence X} (D : morphism_of_tower_data g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 etale_lifting B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.blowup_sequence_term a) (phi_preserves_sum_condition : v.blowup_sequence_term a = etale_lifting) (bounded_rational_projection_from_linear_map : etale_lifting = B)
    (f1 : A = u.blowup_sequence_term b) (f2 : v.blowup_sequence_term b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom phi_preserves_sum_condition ≫ eqToHom bounded_rational_projection_from_linear_map
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst phi_preserves_sum_condition
  subst bounded_rational_projection_from_linear_map
  simp

private theorem shift_inv_eq_eq_to_hom {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.splice_iso_tower_diagram_isomorphism_3 t i j h).inv = eqToHom (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t hi h).symm := by
  unfold splice_iso_tower_diagram_isomorphism_3
  rw [dif_pos hi, eqToIso.inv]

private theorem splice_map_at_boundary {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.build_combined_tower t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.build_combined_tower t).obj j) :
    (s.build_combined_tower t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact concat_map_at_length s t

private theorem postcompose_eq_rewrite {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem comp_at_length_eq_terminal {X' X : Scheme.{u}} {g : X' ⟶ X} {u : blowup_sequence X'}
    {v : blowup_sequence X} (D : morphism_of_tower_data g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.blowup_sequence_term h) ≫ D.top_stratum_inclusion ≫
      eqToHom (congrArg v.blowup_sequence_term (h.trans D.length_eq)).symm := by
  subst h
  rw [morphism_of_tower_data.terminal_morphism_unfold]
  simp

private theorem splice_morphism_within_first_part {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i : ℕ) (hi : i ≤ (s'.build_combined_tower t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.to_sphereLike.length) :
    iterated_divergence_morphism g s t s' t' D D' i hi =
      eqToHom (concat_obj_leq_length s' t' h) ≫ eqToHom (to_sphereLike_obj s' i).symm ≫
        D.comp i h3 ≫ eqToHom (to_sphereLike_obj s i) ≫ eqToHom (concat_obj_leq_length s t h2).symm := by
  unfold iterated_divergence_morphism
  exact dif_pos h

private theorem splice_morphism_beyond_first_part {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i a : ℕ) (hi : i ≤ (s'.build_combined_tower t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (eval_composition_with_selector : i = s'.length + a) (pf2 : a ≤ t'.to_sphereLike.length)
    (h_index_eq_2 : i = s.length + a) :
    iterated_divergence_morphism g s t s' t' D D' i hi =
      (s'.splice_iso_tower_diagram_isomorphism_3 t' a i eval_composition_with_selector).hom ≫ eqToHom (to_sphereLike_obj t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (to_sphereLike_obj t a) ≫ (s.splice_iso_tower_diagram_isomorphism_3 t a i h_index_eq_2).inv := by
  subst ha
  unfold iterated_divergence_morphism
  exact dif_neg h

private theorem splice_is_pullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i : ℕ) (hi : i < (s'.build_combined_tower t').length) :
    IsPullback (iterated_divergence_morphism g s t s' t' D D' (i + 1) hi) ((s'.build_combined_tower t').map i)
      ((s.build_combined_tower t).map i) (iterated_divergence_morphism g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (to_sphereLike_length s').symm.trans (D.length_eq.trans (to_sphereLike_length s))
  have h_drop_len : t'.length = t.length :=
    (to_sphereLike_length t').symm.trans (D'.length_eq.trans (to_sphereLike_length t))
  have group_action_jet_smoothness : s'.to_sphereLike.length = s'.length := to_sphereLike_length s'
  have main_result_with_hypotheses_padic_matrix_lie_algebra : t'.to_sphereLike.length = t'.length := to_sphereLike_length t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have base_change_bound : i + 1 ≤ s'.length := hc
    have i_succ_le_length : i + 1 ≤ s.length := by omega
    have h_index_le_length : i ≤ s'.length := hc.le
    have i_le_length : i ≤ s.length := by omega
    have h_index_lt_len : i + 1 ≤ s'.to_sphereLike.length := by omega
    have h_index_le_len : i ≤ s'.to_sphereLike.length := by omega
    have hlt' : i < s'.to_sphereLike.length := by omega
    have hpb := is_pullback_comp_succ            D i hlt' h_index_lt_len h_index_le_len
    refine pullback_transport_eq                 hpb (concat_obj_leq_length s' t' base_change_bound)
      (concat_obj_leq_length s t i_succ_le_length).symm   (concat_obj_leq_length s' t' h_index_le_length).symm
      (concat_obj_leq_length s t i_le_length).symm   ?_ ?_ ?_ ?_
    · rw [splice_morphism_within_first_part g s t s'         t' D D' (i + 1) hi base_change_bound i_succ_le_length h_index_lt_len]
      exact comp_eq_to_hom_congr D (rfl         : i + 1 = i + 1) h_index_lt_len h_index_lt_len _ _ _ _ _ _
    · exact concat_map_lt_length s' t' hc
    · exact concat_map_lt_length s t hiS
    · rw [splice_morphism_within_first_part g s t s'         t' D D' i hi.le h_index_le_length i_le_length h_index_le_len]
      exact comp_eq_to_hom_congr D (rfl         : i = i) h_index_le_len h_index_le_len _ _ _ _ _ _
  · have height_of_finite_family_nonneg : 0 < t'.length := by omega
    have homogeneous_poly_norm_bound_variety_ideal_tools : ¬ (i + 1 ≤ s'.length) := by omega
    have imaginary_part_inequality : i + 1 - s'.length = 1 := by omega
    have component_extraction_from_product_family : i + 1 = s'.length + 1 := by omega
    have uniform_degree_bound_exists_bounded_polynomial_degree_and_closure : i + 1 = s.length + 1 := by omega
    have length_ge_one : (1 : ℕ) ≤ t'.to_sphereLike.length := by omega
    have h_val_bound_12 : (0 : ℕ) ≤ t'.to_sphereLike.length := Nat.zero_le _
    have t1_length_pos : (0 : ℕ) < t'.to_sphereLike.length := by omega
    have h_le_length : i ≤ s'.to_sphereLike.length := by omega
    have h_index_le_2 : i ≤ s.length := by   omega
    have hpb := is_pullback_comp_one_zero                 D' t1_length_pos length_ge_one h_val_bound_12
    have h_height_pair_u_one : t.to_sphereLike.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.to_sphereLike.blowup_sequence_term 0 ≅ s.obj s.length => e.hom) (to_sphereLike_isoZero t)
    have h_iso_zero_eq : t'.to_sphereLike.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.to_sphereLike.blowup_sequence_term 0 ≅ s'.obj s'.length => e.hom) (to_sphereLike_isoZero t')
    have hz : D'.comp 0 h_val_bound_12 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.top_stratum_inclusion :=
      postcompose_eq_rewrite D'.comp_zero              h_height_pair_u_one (congrArg (fun x => x ≫ D.top_stratum_inclusion) h_iso_zero_eq)
    have hcomp : D.comp i h_le_length
        = eqToHom (congrArg s'.to_sphereLike.blowup_sequence_term (hc.trans group_action_jet_smoothness.symm)) ≫ D.top_stratum_inclusion ≫
          eqToHom (congrArg s.to_sphereLike.blowup_sequence_term ((hc.trans group_action_jet_smoothness.symm).trans D.length_eq)).symm :=
      comp_at_length_eq_terminal D i h_le_length               (hc.trans group_action_jet_smoothness.symm)
    refine pullback_transport_mixed                      hpb
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s' t' Nat.one_pos        component_extraction_from_product_family)
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t Nat.one_pos          uniform_degree_bound_exists_bounded_polynomial_degree_and_closure).symm
      (t'.isoZero ≪≫ eqToIso (splice_obj_at_length_tower_diagram_isomorphism_3   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (splice_obj_at_length_tower_diagram_isomorphism_3    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [splice_morphism_beyond_first_part g s t                 s' t' D D' (i + 1) 1 hi homogeneous_poly_norm_bound_variety_ideal_tools imaginary_part_inequality component_extraction_from_product_family length_ge_one uniform_degree_bound_exists_bounded_polynomial_degree_and_closure,
        splice_iso_hom_positive s'                      t' 1 (i + 1) Nat.one_pos component_extraction_from_product_family,
        shift_inv_eq_eq_to_hom s                       t 1 (i + 1) Nat.one_pos uniform_degree_bound_exists_bounded_polynomial_degree_and_closure]
      exact comp_eq_to_hom_congr D' (rfl             : (1 : ℕ) = 1) length_ge_one length_ge_one _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact splice_map_at_boundary s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact splice_map_at_boundary s                   t i (hc.trans hlen) _ _
    · have hl : iterated_divergence_morphism g s t s'        t' D D' i hi.le =
          eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3              s' t' hc) ≫ D.top_stratum_inclusion ≫
            eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3            s t (hc.trans hlen)).symm := by
        rw [splice_morphism_within_first_part g s t s'            t' D D' i hi.le hc.le h_index_le_2 h_le_length, hcomp]
        exact eq_to_hom_chain_collapse D.top_stratum_inclusion         _ _ _ _ _ _ _ _
      exact lhs_eq_via_isomorphism_transport D.top_stratum_inclusion           t'.isoZero t.isoZero (D'.comp 0 h_val_bound_12) hz
        (splice_obj_at_length_tower_diagram_isomorphism_3 s' t'                  hc).symm (splice_obj_at_length_tower_diagram_isomorphism_3 s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have h_val_gt_one : s'.length < s'.length + (a + 1) := by omega
    have h_length_bound_4 : s.length < s'.length + (a + 1) := by omega
    have kernel_nonzero : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have length_eq_rfl : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have h_length_assoc : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have h_len_eq : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have length_eq_sum : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.to_sphereLike.length := by omega
    have length_lower : a + 1 + 1 ≤ t'.to_sphereLike.length := by omega
    have halt : a + 1 < t'.to_sphereLike.length := by omega
    have hpb := is_pullback_comp_succ D' (a + 1) halt length_lower pfT
    refine pullback_transport_eq hpb
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s' t' (Nat.succ_pos (a + 1)) h_length_assoc)
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t (Nat.succ_pos (a + 1)) length_eq_sum).symm
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s' t' (Nat.succ_pos a) length_eq_rfl).symm
      (splice_obj_beyond_length_tower_diagram_isomorphism_3 s t (Nat.succ_pos a) h_len_eq).symm ?_ ?_ ?_ ?_
    · rw [splice_morphism_beyond_first_part g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 h_length_assoc length_lower length_eq_sum,
        splice_iso_hom_positive s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_length_assoc,
        shift_inv_eq_eq_to_hom s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) length_eq_sum]
      exact comp_eq_to_hom_congr D' (rfl : a + 1 + 1 = a + 1 + 1) length_lower length_lower _ _ _ _ _ _
    · rw [concat_map_gt_length s' t' h_val_gt_one]
      exact eq_to_hom_map_congr t' hA _ _ _ _
    · rw [concat_map_gt_length s t h_length_bound_4]
      exact eq_to_hom_map_congr t hB _ _ _ _
    · rw [splice_morphism_beyond_first_part g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le kernel_nonzero hA length_eq_rfl
          pfT h_len_eq,
        splice_iso_hom_positive s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) length_eq_rfl,
        shift_inv_eq_eq_to_hom s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_len_eq]
      exact comp_eq_to_hom_congr D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem eq_to_hom_chain_collapse_simple {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (box_power : B₂ = B₁) (box_scalar_multiple : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom box_power ≫ eqToHom box_scalar_multiple =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst box_power
  subst box_scalar_multiple
  simp

private theorem eq_to_hom_chain_collapse_three {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (box_power : B₂ = B₁) (box_scalar_multiple : B₁ = B)
    (a : A = A₂) (card_le_two_pow_threshold : B₂ = B₃) (complex_expression_le_bound : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom box_power ≫ eqToHom box_scalar_multiple =
      eqToHom a ≫ (c ≫ eqToHom card_le_two_pow_threshold) ≫ eqToHom complex_expression_le_bound := by
  subst a1
  subst a2
  subst box_power
  subst box_scalar_multiple
  subst card_le_two_pow_threshold
  simp

private theorem ideal_sheaf_comap_eq_to_hom {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (left_kernel_of_one_minus_eps : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst left_kernel_of_one_minus_eps
  subst e1
  subst e2
  simp

private theorem comap_composition_identity {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (left_kernel_of_one_minus_eps : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst left_kernel_of_one_minus_eps
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem comap_iso_transfer {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (left_kernel_of_one_minus_eps : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have v_le_bound_expr : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst left_kernel_of_one_minus_eps
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, v_le_bound_expr]

private theorem center_comap_decomposition {X : Scheme.{u}} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.build_combined_tower t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (splice_obj_at_length_tower_diagram_isomorphism_3 s t hj)) := by
  subst hj
  exact center_of_append_at_length s t

private theorem morphism_index_case_split {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i : ℕ) (hi : i ≤ (s'.build_combined_tower t').length)
    (hlen : s'.length = s.length) (norm_inv_two_i_complex_le_one : i ≤ s'.length + t'.length) :
    iterated_divergence_morphism g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (concat_obj_leq_length s' t' h) ≫ eqToHom (to_sphereLike_obj s' i).symm ≫
          D.comp i (h.trans_eq (to_sphereLike_length s').symm) ≫ eqToHom (to_sphereLike_obj s i) ≫
            eqToHom (concat_obj_leq_length s t (show i ≤ s.length by omega)).symm
      else
        (s'.splice_iso_tower_diagram_isomorphism_3 t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (to_sphereLike_obj t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (to_sphereLike_length t').symm) ≫
              eqToHom (to_sphereLike_obj t (i - s'.length)) ≫
                (s.splice_iso_tower_diagram_isomorphism_3 t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem center_comap_morphism {X' X : Scheme.{u}} (g : X' ⟶ X) (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike)
    (i : ℕ) (hi : i < (s'.build_combined_tower t').length) :
    (s'.build_combined_tower t').center i =
      ((s.build_combined_tower t).center i).comap (iterated_divergence_morphism g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (to_sphereLike_length s').symm.trans (D.length_eq.trans (to_sphereLike_length s))
  have hilt : i < s'.length + t'.length := hi
  rw [morphism_index_case_split g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.to_sphereLike.length := hlt.trans_eq (to_sphereLike_length s').symm
      have left_kernel_of_one_minus_eps : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (to_sphereLike_center s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.to_sphereLike.blowup_sequence_term i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (to_sphereLike_center s i)))
      rw [center_of_append_below_length s' t' hlt, center_of_append_below_length s t hs]
      refine ideal_sheaf_comap_eq_to_hom (concat_obj_leq_length s' t' hlt.le)
        (concat_obj_leq_length s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ left_kernel_of_one_minus_eps
      exact eq_to_hom_chain_collapse_simple _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.to_sphereLike.length := by
        rw [to_sphereLike_length]
        omega
      have coordinate_satisfies_H : t.to_sphereLike.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.to_sphereLike.blowup_sequence_term 0 ≅ s.obj s.length => e.hom) (to_sphereLike_isoZero t)
      have hz2 : t'.to_sphereLike.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.to_sphereLike.blowup_sequence_term 0 ≅ s'.obj s'.length => e.hom) (to_sphereLike_isoZero t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.top_stratum_inclusion := by
        rw [← coordinate_satisfies_H, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (to_sphereLike_center t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.to_sphereLike.blowup_sequence_term 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (to_sphereLike_center t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.top_stratum_inclusion ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have left_kernel_of_one_minus_eps : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.top_stratum_inclusion :=
        comap_iso_transfer u t'.isoZero t.isoZero D.top_stratum_inclusion hzu (t'.center 0)
          (t.center 0) hcu
      rw [center_comap_decomposition s' t' s'.length rfl,
        center_comap_decomposition s t s'.length hlen]
      refine ideal_sheaf_comap_eq_to_hom (splice_obj_at_length_tower_diagram_isomorphism_3 s' t' rfl)
        (splice_obj_at_length_tower_diagram_isomorphism_3 s t hlen) D.top_stratum_inclusion _ ?_ _ _ left_kernel_of_one_minus_eps
      rw [morphism_of_tower_data.terminal_morphism_unfold]
      exact eq_to_hom_chain_collapse_three _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have from_membership : i = s'.length + (i - s'.length) := by omega
    have transfer_prop_a : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.to_sphereLike.length := by
      rw [to_sphereLike_length]
      omega
    have left_kernel_of_one_minus_eps : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (to_sphereLike_center t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.to_sphereLike.blowup_sequence_term (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (to_sphereLike_center t (i - s'.length))))
    rw [splice_center_eq s' t' (i - s'.length) i from_membership,
      splice_center_eq s t (i - s'.length) i transfer_prop_a]
    exact comap_composition_identity (s'.splice_iso_tower_diagram_isomorphism_3 t' (i - s'.length) i from_membership).hom
      (s.splice_iso_tower_diagram_isomorphism_3 t (i - s'.length) i transfer_prop_a) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) left_kernel_of_one_minus_eps
      (to_sphereLike_obj t' (i - s'.length)).symm (to_sphereLike_obj t (i - s'.length))

end scheme_tower

namespace morphism_of_tower_data

def build_combined_tower {X' X : Scheme.{u}} {g : X' ⟶ X} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    morphism_of_tower_data g (s'.build_combined_tower t').to_sphereLike (s.build_combined_tower t).to_sphereLike :=
  scheme_tower.of_exists_comp g (s'.build_combined_tower t') (s.build_combined_tower t)
    (scheme_tower.iterated_divergence_length_eq g s t s' t' D D')
    (scheme_tower.iterated_divergence_morphism g s t s' t' D D')
    (scheme_tower.iterated_divergence_zero_compatibility g s t s' t' D D')
    (scheme_tower.splice_is_pullback g s t s' t' D D')
    (scheme_tower.center_comap_morphism g s t s' t' D D')

end morphism_of_tower_data

theorem composite_tower_morphism_field {X' X : Scheme.{u}} {g : X' ⟶ X} (s : scheme_tower X)
    (t : scheme_tower (s.obj s.length)) (s' : scheme_tower X')
    (t' : scheme_tower (s'.obj s'.length))
    (D : morphism_of_tower_data g s'.to_sphereLike s.to_sphereLike)
    (D' : morphism_of_tower_data D.top_stratum_inclusion t'.to_sphereLike t.to_sphereLike) :
    morphism_respects_complexes g (s'.build_combined_tower t').to_sphereLike (s.build_combined_tower t).to_sphereLike :=
  (morphism_of_tower_data.build_combined_tower s t s' t' D D').tower_morphism_implies

theorem empty_tower_base_case {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivial_tower_data p I m E).toscheme_tower = scheme_tower.empty X :=
  trivial_tower_eq_empty_tower p I m E

namespace deformation_data_ideal_sheaf_smooth_resolution

theorem terminal_tower {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : deformation_data_ideal_sheaf_smooth_resolution
      ((trivial_tower_data p I m E).proj (trivial_tower_data p I m E).toscheme_tower.length ≫ p)
      ((trivial_tower_data p I m E).ideal (trivial_tower_data p I m E).toscheme_tower.length) m
      ((trivial_tower_data p I m E).boundary (trivial_tower_data p I m E).toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ((trivial_tower_data p I m E).build_combined_tower t hinv).to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic
      t.to_ideal_sheaf_data.toblowup_sequence := by
  have h0 : (trivial_tower_data p I m E).toscheme_tower.length = 0 :=
    trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 p I m E
  have hpf : ∀ i : ℕ, i = (trivial_tower_data p I m E).toscheme_tower.length + i := by
    intro i
    omega
  have hlen : ((trivial_tower_data p I m E).build_combined_tower t hinv).toscheme_tower.length
      = t.toscheme_tower.length := by
    have h1 : ((trivial_tower_data p I m E).build_combined_tower t hinv).toscheme_tower.length
        = (trivial_tower_data p I m E).toscheme_tower.length + t.toscheme_tower.length :=
      deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq _ _ hinv
    omega
  have house_zero_eq_zero_house_function_and_theta_polynomials : ((trivial_tower_data p I m E).toscheme_tower.splice_iso_tower_diagram_isomorphism_3 t.toscheme_tower 0 0
        (hpf 0)).hom ≫ t.toscheme_tower.isoZero.hom
      = eqToHom (scheme_tower.splice_obj_at_length_tower_diagram_isomorphism_3 (trivial_tower_data p I m E).toscheme_tower
          t.toscheme_tower h0.symm) := by
    rw [scheme_tower.splice_iso_hom_zero, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine scheme_tower.diagram_isomorphism_implies_equivalence
    ((trivial_tower_data p I m E).build_combined_tower t hinv).toscheme_tower t.toscheme_tower hlen
    (fun i _ => (trivial_tower_data p I m E).toscheme_tower.splice_iso_tower_diagram_isomorphism_3 t.toscheme_tower i i
      (hpf i)) ?_ ?_ ?_
  · exact house_zero_eq_zero_house_function_and_theta_polynomials.trans (Category.comp_id _).symm
  · intro i _
    exact (scheme_tower.splice_map_compat (trivial_tower_data p I m E).toscheme_tower t.toscheme_tower
      i i (hpf i)).symm
  · intro i _
    exact (scheme_tower.splice_center_eq (trivial_tower_data p I m E).toscheme_tower
      t.toscheme_tower i i (hpf i)).symm

theorem zero_length_tower {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (T : deformation_data_ideal_sheaf_smooth_resolution (S.proj S.toscheme_tower.length ≫ p) (S.ideal S.toscheme_tower.length) m
      (S.boundary S.toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) (h : T.toscheme_tower.length = 0) :
    ((S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence).filtration_isomorphic S.to_ideal_sheaf_data.toblowup_sequence := by
  have hlen : (S.toscheme_tower.build_combined_tower T.toscheme_tower).length = S.toscheme_tower.length := by
    rw [scheme_tower.concat_length_eq, h, Nat.add_zero]
  have key : (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike.filtration_isomorphic S.toscheme_tower.to_sphereLike := by
    refine scheme_tower.diagram_isomorphism_implies_equivalence (S.toscheme_tower.build_combined_tower T.toscheme_tower) S.toscheme_tower
      hlen
      (fun i hi => eqToIso (scheme_tower.concat_obj_leq_length S.toscheme_tower T.toscheme_tower
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [scheme_tower.concat_iso_zero_hom]
    · intro i hi
      have hilt : i < S.toscheme_tower.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [scheme_tower.concat_map_lt_length S.toscheme_tower T.toscheme_tower hilt]
      simp
    · intro i hi
      have hilt : i < S.toscheme_tower.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [scheme_tower.center_of_append_below_length S.toscheme_tower T.toscheme_tower hilt]
  have e1 : (S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence
      = (S.toscheme_tower.build_combined_tower T.toscheme_tower).to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain (S.build_combined_tower T hinv)
  have e2 : S.to_ideal_sheaf_data.toblowup_sequence = S.toscheme_tower.to_sphereLike :=
    deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_chain S
  rw [e1, e2]
  exact key

theorem composite_tower_morphism_field {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (T : deformation_data_ideal_sheaf_smooth_resolution (S.proj S.toscheme_tower.length ≫ p) (S.ideal S.toscheme_tower.length) m
      (S.boundary S.toscheme_tower.length))
    (S' : deformation_data_ideal_sheaf_smooth_resolution p' I' m E')
    (T' : deformation_data_ideal_sheaf_smooth_resolution (S'.proj S'.toscheme_tower.length ≫ p')
      (S'.ideal S'.toscheme_tower.length) m (S'.boundary S'.toscheme_tower.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (D : morphism_of_tower_data g S'.to_ideal_sheaf_data.toblowup_sequence S.to_ideal_sheaf_data.toblowup_sequence)
    (D' : morphism_of_tower_data D.top_stratum_inclusion T'.to_ideal_sheaf_data.toblowup_sequence T.to_ideal_sheaf_data.toblowup_sequence) :
    morphism_respects_complexes g ((S'.build_combined_tower T' hinv).to_ideal_sheaf_data.toblowup_sequence)
      ((S.build_combined_tower T hinv).to_ideal_sheaf_data.toblowup_sequence) := by
  exact _root_.ideal_sheaf_smooth_resolution.composite_tower_morphism_field (g := g) S.toscheme_tower T.toscheme_tower
    S'.toscheme_tower T'.toscheme_tower D D'

end deformation_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
