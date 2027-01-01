import Saniwa.Text

open Saniwa.Text

-- RFC 3986, sections 1.1.2, 3 and 6.2.2
#guard
  ["ftp://ftp.is.co.za/rfc/rfc1808.txt", "http://www.ietf.org/rfc/rfc2396.txt",
    "ldap://[2001:db8::7]/c=GB?objectClass?one", "mailto:John.Doe@example.com",
    "news:comp.infosystems.www.servers.unix", "tel:+1-816-555-1212", "telnet://192.0.2.16:80/",
    "urn:oasis:names:specification:docbook:dtd:xml:4.1.2",
    "foo://example.com:8042/over/there?name=ferret#nose", "urn:example:animal:ferret:nose",
    "eXAMPLE://a/./b/../b/%63/%7bfoo%7d", "example://a/b/c/%7Bfoo%7D"].all isUri

-- Relative references, section 5.4
#guard
  ["", "g", "./g", "g/", "/g", "//g", "?y", "g?y", "#s", "g#s", ".", "..", "../g", ";x"].all
    fun value => !isUri value

-- Scheme
#guard ["a:", "a+b-c.9:x", "A:x"].all isUri
#guard [":x", "1a:x", "+a:x", "a_b:x", "a b:x"].all fun value => !isUri value

-- Authority
#guard
  ["http://", "file:///etc/hosts", "http://user:pw@host:8080/", "http://host:/", "http://@host",
    "http://256.256.256.256/", "http://a%20b/", "http://host?q", "http://host#f"].all isUri
#guard
  ["http://a@b@c/", "http://host:8a/", "http://host:80:80/", "http://[user]@host/",
    "http://exa mple.org/", "http://a/[1]"].all fun value => !isUri value

-- IP literals
#guard
  ["http://[::]/", "http://[::1]:80/", "http://[1::]/", "http://[1:2:3:4:5:6:7:8]/",
    "http://[1:2:3:4:5:6:7::]/", "http://[::2:3:4:5:6:7:8]/", "http://[ABCD:ef01::]/",
    "http://[::ffff:192.0.2.1]/", "http://[1:2:3:4:5:6:192.0.2.1]/", "http://[v1.fe:80]/",
    "http://[VF.a]/"].all isUri
#guard
  ["http://[]/", "http://[1:2:3:4:5:6:7]/", "http://[1:2:3:4:5:6:7:8:9]/",
    "http://[1:2:3:4::5:6:7:8]/", "http://[1::2::3]/", "http://[:::]/", "http://[:1::]/",
    "http://[12345::]/", "http://[g::]/", "http://[1:2:3:4:5:6:7:192.0.2.1]/",
    "http://[192.0.2.1::]/", "http://[::256.0.0.1]/", "http://[::01.0.0.1]/", "http://[::1.2.3]/",
    "http://[v.a]/", "http://[v1.]/", "http://[::1", "http://::1]/", "http://[::1]x/",
    "http://[fe80::1%25en0]/"].all fun value => !isUri value

-- Percent encoding, query and fragment
#guard ["a:%41", "a:%aF", "a:?b?c/d", "a:#b?c/d", "a:#%20", "a:?", "a:#"].all isUri
#guard
  ["a:%", "a:%4", "a:%zz", "a:?%", "a:#%2", "a:#b#c", "a:<b>", "a:b c", "a:é", "a:\n",
    "a:\\b"].all fun value => !isUri value

example : isUri "https://example.org/a%20b?c#d" = true := by decide
example : isUri "example.org/a" = false := by decide
