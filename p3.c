#include <limits.h>

/*@ axiomatic VModel {
      logic integer V(integer k);
  }
*/

/*@
  requires n > 1;
  requires \valid(a + (0 .. n-1));
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // left rotation postconditions
  ensures \forall integer i; 0 <= i < n-1 ==> a[i] == V(i+1);
  ensures a[n-1] == V(0);

  assigns a[0 .. n-1];
*/
void rotate_by_1_satisfy(int *a, int n)
{
    if (n <= 0) return;
    int temp = a[0];
    
    /*@
      loop invariant 0 <= i <= n - 1;
      loop invariant \forall integer k; 0 <= k < i ==> a[k] == \at(a[k+1], Pre);
      loop invariant \forall integer k; i <= k < n ==> a[k] == \at(a[k], Pre);
      loop assigns i, a[0 .. n-2];
      loop variant n - 1 - i;
    */
    for (int i = 0; i < n - 1; i++) {
        a[i] = a[i + 1];
    }
    a[n - 1] = temp;
}

/*@
  requires n > 1;
  requires \valid(a + (0 .. n-1));
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // left rotation postconditions
  ensures \forall integer i; 0 <= i < n-1 ==> a[i] == V(i+1);
  ensures a[n-1] == V(0);

  assigns a[0 .. n-1];
*/
void rotate_by_1_falsify(int *a, int n)
{
    if (n <= 0) return;
    int temp = a[0];
    for (int i = 0; i < n - 1; i++) {
        a[i] = a[i + 1];
    }
    a[n - 1] = temp;
}
